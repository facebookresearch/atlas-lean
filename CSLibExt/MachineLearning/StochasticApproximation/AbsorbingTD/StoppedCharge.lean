/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ReachablePaths

/-!
# Stopped path-charge algebra for finite strings
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Real internal path charge: sum of edge charges `a` along a nonempty string `s`. -/
def prefixCharge (a : S → S → ℝ) (k : ℕ) (s : Fin (k + 1) → S) : ℝ :=
  ∑ ℓ : Fin k, a (s ℓ.castSucc) (s ℓ.succ)

/-- Survivor charge: mass-weighted sum of internal path charges over live strings. -/
noncomputable def survivorCharge (C : ChainData S T) (nu : S → ℝ)
    (a : S → S → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s * prefixCharge S a k s

/-- Completed charge: mass-weighted stopped charge exiting to a terminal state. -/
noncomputable def completedCharge (C : ChainData S T) (nu : S → ℝ)
    (a : S → S → ℝ) (b : S → T → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Fin (k + 1) → S, ∑ z : T, prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z *
    (prefixCharge S a k s + b (s (Fin.last k)) z)

omit [Fintype S] in
/-- Appending `x` adds exactly the final edge charge `a (s_last, x)`. -/
theorem prefixCharge_snoc (a : S → S → ℝ) (k : ℕ)
    (s : Fin (k + 1) → S) (x : S) :
    prefixCharge S a (k + 1)
        (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
      = prefixCharge S a k s + a (s (Fin.last k)) x := by
  classical
  simp only [prefixCharge]
  have hcast : ∀ i : Fin (k + 1),
      (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) i.castSucc = s i :=
    fun i => Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) x s i
  have hlast : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
      (Fin.last (k + 1)) = x :=
    Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => S) x s
  have hsplit := Fin.sum_univ_castSucc
    (fun ℓ : Fin (k + 1) => a
      ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) ℓ.castSucc)
      ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) ℓ.succ))
  have hold : (∑ i : Fin k, a
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) i.castSucc.castSucc)
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) i.castSucc.succ))
      = (∑ ℓ : Fin k, a (s ℓ.castSucc) (s ℓ.succ)) := by
    apply Finset.sum_congr rfl
    intro ℓ _
    have hsucc : ℓ.castSucc.succ = ℓ.succ.castSucc :=
      Fin.succ_castSucc ℓ
    rw [hsucc, hcast ℓ.castSucc, hcast ℓ.succ]
  have hfin : a
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
          (Fin.last k).castSucc)
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
          (Fin.last k).succ)
      = a (s (Fin.last k)) x := by
    have hmid : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
          (Fin.last k).castSucc = s (Fin.last k) :=
      Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) x s (Fin.last k)
    have hfin2 : (Fin.last k).succ = Fin.last (k + 1) :=
      Fin.succ_last k
    rw [hmid, hfin2, hlast]
  rw [hsplit, hold, hfin]

/-- One-step conservation: survivor next plus completed now equals survivor now. -/
theorem survivorCharge_succ_add_completedCharge (C : ChainData S T)
    (nu : S → ℝ) (a : S → S → ℝ) (b : S → T → ℝ)
    (hrow : ∀ i : S, (∑ j : S, C.Q i j) + (∑ z : T, C.U i z) = 1)
    (hzero : ∀ i : S, (∑ j : S, C.Q i j * a i j) +
      (∑ z : T, C.U i z * b i z) = 0)
    (k : ℕ) :
    survivorCharge S T C nu a (k + 1) + completedCharge S T C nu a b k
      = survivorCharge S T C nu a k := by
  classical
  have hlocal : ∀ (i : S) (u : ℝ),
      (∑ j : S, C.Q i j * (u + a i j)) +
        (∑ z : T, C.U i z * (u + b i z)) = u := by
    intro i u
    have hexpandQ : ∀ j : S, C.Q i j * (u + a i j)
        = C.Q i j * u + C.Q i j * a i j := fun j => mul_add _ _ _
    have hexpandU : ∀ z : T, C.U i z * (u + b i z)
        = C.U i z * u + C.U i z * b i z := fun z => mul_add _ _ _
    simp only [hexpandQ, hexpandU, Finset.sum_add_distrib]
    have hQu : (∑ j : S, C.Q i j * u) = (∑ j : S, C.Q i j) * u :=
      (Finset.sum_mul Finset.univ (fun j => C.Q i j) u).symm
    have hUu : (∑ z : T, C.U i z * u) = (∑ z : T, C.U i z) * u :=
      (Finset.sum_mul Finset.univ (fun z => C.U i z) u).symm
    rw [hQu, hUu]
    calc (((∑ j : S, C.Q i j) * u + ∑ j : S, C.Q i j * a i j) +
          ((∑ z : T, C.U i z) * u + ∑ z : T, C.U i z * b i z))
        = ((∑ j : S, C.Q i j) + (∑ z : T, C.U i z)) * u +
          ((∑ j : S, C.Q i j * a i j) + (∑ z : T, C.U i z * b i z)) := by ring
      _ = 1 * u + 0 := by rw [hrow i, hzero i]
      _ = u := by simp
  have hpoint : ∀ s : Fin (k + 1) → S,
      (∑ x : S, prefixMassAt S T C nu (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) *
        prefixCharge S a (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)))
        + (∑ z : T, prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z *
          (prefixCharge S a k s + b (s (Fin.last k)) z))
      = prefixMassAt S T C nu k s * prefixCharge S a k s := by
    intro s
    have hW : ∀ x : S, prefixMassAt S T C nu (k + 1)
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
          = prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) x :=
      fun x => prefixMassAt_snoc S T C nu k s x
    have hC : ∀ x : S, prefixCharge S a (k + 1)
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
          = prefixCharge S a k s + a (s (Fin.last k)) x :=
      fun x => prefixCharge_snoc S a k s x
    have hterm : ∀ x : S, prefixMassAt S T C nu (k + 1)
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) *
          prefixCharge S a (k + 1)
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s))
        = prefixMassAt S T C nu k s *
          (C.Q (s (Fin.last k)) x *
            (prefixCharge S a k s + a (s (Fin.last k)) x)) := by
      intro x
      rw [hW x, hC x, mul_assoc]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    have hfac1 : (∑ x : S, prefixMassAt S T C nu k s *
            (C.Q (s (Fin.last k)) x *
              (prefixCharge S a k s + a (s (Fin.last k)) x)))
        = prefixMassAt S T C nu k s *
          (∑ x : S, C.Q (s (Fin.last k)) x *
            (prefixCharge S a k s + a (s (Fin.last k)) x)) := by
      rw [Finset.mul_sum]
    have hfac2 : (∑ z : T, prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z *
            (prefixCharge S a k s + b (s (Fin.last k)) z))
        = prefixMassAt S T C nu k s *
          (∑ z : T, C.U (s (Fin.last k)) z *
            (prefixCharge S a k s + b (s (Fin.last k)) z)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hfac1, hfac2, ← mul_add, hlocal]
  have hreindex : survivorCharge S T C nu a (k + 1)
      = ∑ s : Fin (k + 1) → S, ∑ x : S,
        prefixMassAt S T C nu (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) *
        prefixCharge S a (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (x, s)) := by
    simp only [survivorCharge]
    have hE := Fintype.sum_equiv
      (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S))
      (fun p : S × (Fin (k + 1) → S) =>
        prefixMassAt S T C nu (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) p) *
        prefixCharge S a (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) p))
      (fun t : Fin (k + 1 + 1) → S =>
        prefixMassAt S T C nu (k + 1) t * prefixCharge S a (k + 1) t)
      (fun p => rfl)
    rw [← hE]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hreindex]
  simp only [survivorCharge, completedCharge]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => hpoint s

/-- Partial sums of completed charges telescope to minus the survivor charge. -/
theorem sum_completedCharge_eq_neg_survivorCharge (C : ChainData S T)
    (nu : S → ℝ) (a : S → S → ℝ) (b : S → T → ℝ)
    (hrow : ∀ i : S, (∑ j : S, C.Q i j) + (∑ z : T, C.U i z) = 1)
    (hzero : ∀ i : S, (∑ j : S, C.Q i j * a i j) +
      (∑ z : T, C.U i z * b i z) = 0)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, completedCharge S T C nu a b k
      = -survivorCharge S T C nu a N := by
  classical
  have hstep : ∀ k : ℕ, completedCharge S T C nu a b k
      = survivorCharge S T C nu a k - survivorCharge S T C nu a (k + 1) := by
    intro k
    have h := survivorCharge_succ_add_completedCharge S T C nu a b hrow hzero k
    linarith
  have hfix : ∀ k : ℕ, k < N →
      completedCharge S T C nu a b k
        = survivorCharge S T C nu a k - survivorCharge S T C nu a (k + 1) :=
    fun k _ => hstep k
  have hsum : ∑ k ∈ Finset.range N, completedCharge S T C nu a b k
      = ∑ k ∈ Finset.range N,
        (survivorCharge S T C nu a k - survivorCharge S T C nu a (k + 1)) :=
    Finset.sum_congr rfl fun k hk => hfix k (Finset.mem_range.mp hk)
  rw [hsum, Finset.sum_range_sub']
  have hzero_layer : survivorCharge S T C nu a 0 = 0 := by
    simp [survivorCharge, prefixCharge]
  rw [hzero_layer, zero_sub]

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
