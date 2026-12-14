/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
import Mathlib.Data.List.OfFn

/-!
# Block sampling of discrete-time trajectories

A block of `k` successive controls acts as one update by applying its controls in index
order. Grouping a fine input stream into blocks gives the fine trajectory sampled at
multiples of `k`. For `k > 0`, unpacking a block stream by quotient and remainder is inverse
to grouping. Zero-length blocks act as the identity and require no values of the input type.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- One block update applies the entries in increasing index order. -/
def blockSystem (S : Cslib.FLTS X U) (k : ℕ) : Cslib.FLTS X (Fin k → U) :=
  ⟨fun x controls => (List.ofFn controls).foldl S.tr x⟩

/-- Block `n` contains the input entries in the half-open interval `[k*n, k*(n+1))`. -/
def packInputs (k : ℕ) (input : ℕ → U) (n : ℕ) (i : Fin k) : U :=
  input (k * n + i.val)

/-- Unpack a positive-width block stream, using the quotient as block index and the
remainder as index within the block. -/
def flattenInputs {k : ℕ} (hk : 0 < k) (blocks : ℕ → Fin k → U) (n : ℕ) : U :=
  blocks (n / k) ⟨n % k, Nat.mod_lt n hk⟩

/-- Packing an unpacked positive-width stream recovers every block. -/
theorem packInputs_flattenInputs {k : ℕ} (hk : 0 < k) (blocks : ℕ → Fin k → U) :
    packInputs k (flattenInputs hk blocks) = blocks := by
  funext n i
  simp only [packInputs, flattenInputs, Nat.mul_add_div hk, Nat.mul_add_mod,
    Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt, Nat.add_zero]

/-- Unpacking the blocks of a positive-width grouping recovers the original stream. -/
theorem flattenInputs_packInputs {k : ℕ} (hk : 0 < k) (input : ℕ → U) :
    flattenInputs hk (packInputs k input) = input := by
  funext n
  simp only [flattenInputs, packInputs, Nat.div_add_mod]

private theorem foldBlock_eq (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (k t : ℕ) :
    (List.ofFn fun i : Fin k => input (t + i.val)).foldl S.tr (trajectory S x input t) =
      trajectory S x input (t + k) := by
  induction k generalizing t with
  | zero => simp only [List.ofFn_zero, List.foldl_nil, Nat.add_zero]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
    rw [← trajectory_succ]
    have hinputs : (fun i : Fin k => input (t + (i.val + 1))) =
        fun i => input (t + 1 + i.val) := by
      funext i
      congr 1
      omega
    rw [hinputs, ih]
    congr 1
    omega

/-- The block trajectory for a grouped input is the fine trajectory at times `k*n`. -/
theorem trajectory_blockSystem (S : Cslib.FLTS X U) (k : ℕ) (x : X) (input : ℕ → U) :
    trajectory (blockSystem S k) x (packInputs k input) =
      fun n => trajectory S x input (k * n) := by
  symm
  apply eq_trajectory_of_recurrence
  · simp only [Nat.mul_zero, trajectory_zero]
  · intro n
    rw [Nat.mul_succ]
    exact (foldBlock_eq S x input k (k * n)).symm

/-- Every block stream of positive width realizes the samples of its unpacked fine stream. -/
theorem trajectory_blockSystem_flatten (S : Cslib.FLTS X U) {k : ℕ} (hk : 0 < k) (x : X)
    (blocks : ℕ → Fin k → U) :
    trajectory (blockSystem S k) x blocks =
      fun n => trajectory S x (flattenInputs hk blocks) (k * n) := by
  simpa only [packInputs_flattenInputs] using trajectory_blockSystem S k x (flattenInputs hk blocks)

/-- A zero-length block leaves the state unchanged, even if there is no fine input stream. -/
theorem trajectory_blockSystem_zero (S : Cslib.FLTS X U) (x : X) (blocks : ℕ → Fin 0 → U)
    (n : ℕ) : trajectory (blockSystem S 0) x blocks n = x := by
  induction n with
  | zero => exact trajectory_zero _ _ _
  | succ n ih =>
    rw [trajectory_succ, ih]
    change (List.ofFn (blocks n)).foldl S.tr x = x
    rw [List.ofFn_zero, List.foldl_nil]

end ControlTheory
