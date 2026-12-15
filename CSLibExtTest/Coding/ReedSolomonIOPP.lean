/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomonIOPP
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Tests for interactive oracle proofs of proximity for Reed–Solomon codes

* With proximity parameter `δ = 0` every word counts as far, so no verifier has both perfect
  completeness and soundness error below one: the set is empty.
* The verifier that never reads anything and accepts is complete, makes no query, and has
  soundness error one.
* On a two-point domain, the verifier that reads both input symbols and accepts exactly the
  codewords has soundness error zero for every `δ > 0`, with two queries.
-/

namespace Cslib.CodingTheory.ReedSolomonIOPPTests

open Cslib.CodingTheory ReedSolomon IOPP

/-- A prover that answers every oracle message with a constant word. -/
noncomputable def constProver {A C : Type*} (a : A) : Prover A C :=
  fun _ _ => PMF.pure fun _ => a

theorem relativeDistance_nonneg {F : Type*} [DecidableEq F] {n : ℕ} (f g : Fin n → F) :
    0 ≤ relativeDistance f g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- With `δ = 0` every word is `δ`-far. -/
theorem isFar_zero {F : Type*} [Field F] [DecidableEq F] {n d : ℕ} (α : Fin n → F)
    (f : Fin n → F) : IsFar α d 0 f :=
  fun c _ => relativeDistance_nonneg f c

/-- Boundary probe: for `δ = 0` and `ε < 1` the set of IOPPs is empty, since the zero codeword
is then both accepted with probability one and `0`-far. -/
theorem iopp_eq_empty_of_delta_zero {F A C : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    (α : Fin n → F) (hα : Function.Injective α) (hn : 0 < n) (hd : d ≤ n) (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (q : ℕ) :
    (interactiveOracleProofsOfProximity (A := A) (C := C) α hα hn hd _ 0 ε rfl hε q).1 =
      ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨hcomp, hsound, -⟩ :=
    ((interactiveOracleProofsOfProximity (A := A) (C := C) α hα hn hd _ 0 ε rfl hε q).2
      v).mp hv
  obtain ⟨P, hP⟩ := hcomp 0 (code α d).zero_mem
  have hle := hsound 0 (isFar_zero α 0) P
  rw [hP] at hle
  exact absurd hle (not_le.mpr (ENNReal.ofReal_lt_one.mpr hε1))

/-- The verifier that halts and accepts at once. -/
def acceptAll {F A C : Type*} {n : ℕ} : Verifier F A C n [] :=
  .halt true

theorem execution_acceptAll {F A C : Type*} {n : ℕ} (f : Fin n → F) (P : Prover A C) :
    execution (acceptAll (F := F) (A := A) (C := C)) f P = PMF.pure (true, ∅) := by
  simp [acceptAll, execution, run]

/-- Accepting everything is an IOPP with soundness error one and no queries. -/
theorem acceptAll_mem {F A C : Type*} [Field F] [DecidableEq F] {n d : ℕ} (α : Fin n → F)
    (hα : Function.Injective α) (hn : 0 < n) (hd : d ≤ n) (δ : ℝ) (a : A) :
    acceptAll ∈ (interactiveOracleProofsOfProximity (A := A) (C := C) α hα hn hd _ δ 1 rfl
      zero_le_one 0).1 := by
  refine ((interactiveOracleProofsOfProximity (A := A) (C := C) α hα hn hd _ δ 1 rfl
    zero_le_one 0).2 _).mpr
      ⟨fun f _ => ⟨constProver a, ?_⟩, fun f _ P => ?_, fun f P r hr => ?_⟩
  · rw [execution_acceptAll, PMF.pure_map]
    exact PMF.pure_apply_self _
  · rw [execution_acceptAll, PMF.pure_map, ENNReal.ofReal_one]
    exact PMF.coe_le_one _ _
  · rw [execution_acceptAll, PMF.support_pure, Set.mem_singleton_iff] at hr
    simp [hr]

section ReadBoth

open scoped Classical

/-- On a two-point domain: read both input symbols, then accept exactly when the word read is
a codeword. -/
noncomputable def readBoth {F A C : Type*} [Field F] (α : Fin 2 → F) (d : ℕ) :
    Verifier F A C 2 [] :=
  .readInput 0 fun a => .readInput 1 fun b => .halt (decide (![a, b] ∈ code α d))

theorem execution_readBoth {F A C : Type*} [Field F] (α : Fin 2 → F) (d : ℕ)
    (f : Fin 2 → F) (P : Prover A C) :
    execution (readBoth (A := A) (C := C) α d) f P =
      PMF.pure (decide (f ∈ code α d), {Sum.inl 1, Sum.inl 0}) := by
  have hf : (![f 0, f 1] : Fin 2 → F) = f := by
    ext i
    fin_cases i <;> rfl
  simp [readBoth, execution, run, hf]

/-- Reading the whole input decides membership exactly: for every `δ > 0` it is an IOPP with
soundness error zero and two queries. -/
theorem readBoth_mem {F A C : Type*} [Field F] [DecidableEq F] (α : Fin 2 → F)
    (hα : Function.Injective α) (d : ℕ) (hd : d ≤ 2) (δ : ℝ) (hδ : 0 < δ) (a : A) :
    readBoth α d ∈ (interactiveOracleProofsOfProximity (A := A) (C := C) α hα two_pos hd _ δ 0
      rfl le_rfl 2).1 := by
  refine ((interactiveOracleProofsOfProximity (A := A) (C := C) α hα two_pos hd _ δ 0 rfl
    le_rfl 2).2 _).mpr
      ⟨fun f hf => ⟨constProver a, ?_⟩, fun f hfar P => ?_, fun f P r hr => ?_⟩
  · rw [execution_readBoth, PMF.pure_map, decide_eq_true hf]
    exact PMF.pure_apply_self _
  · have hnot : f ∉ code α d := fun hf => by
      have h := hfar f hf
      simp [relativeDistance] at h
      linarith
    simp [execution_readBoth, hnot]
  · rw [execution_readBoth, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact (Finset.card_insert_le _ _).trans (by simp)

end ReadBoth

end Cslib.CodingTheory.ReedSolomonIOPPTests

end
