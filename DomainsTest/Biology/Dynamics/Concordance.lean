/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.Concordance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for concordance and injectivity under weakly monotonic kinetics

The single decay reaction `A → ∅` is concordant, so the identity kinetics on it
is injective. The reversible pair `A ⇌ B` is concordant, so with unit-rate
mass-action kinetics, any equilibrium stoichiometrically compatible with the
positive equilibrium `(1, 1)` equals it.
The branched network `A → B`, `A → C` is discordant (witnessed by `α = 0` and
`σ = B - C`), so some weakly monotonic kinetics on it is not injective.

Source: Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks",
Mathematical Biosciences 240 (2012), 92–113,
https://doi.org/10.1016/j.mbs.2012.05.004; numbering in arXiv:1109.2923,
Definitions 3.2, 3.8, 4.1, 4.3, 4.5, Propositions 4.8–4.9 and Theorem 4.11.
-/

namespace DomainsTest.Biology.Concordance

open WantedExt.Biology.ConcordanceWanted
open scoped Matrix NNReal

private def src1 : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ => 1

private def prod1 : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ => 0

private theorem concordant_single_decay : IsConcordant src1 prod1 := by
  rintro ⟨α, σ, hL, -, hne, -, h2⟩
  have hL0 := congrFun hL 0
  simp only [coefficientMap, src1, prod1, Fin.sum_univ_one, NNReal.coe_one,
    NNReal.coe_zero, Pi.zero_apply] at hL0
  have hα0 : α 0 = 0 := by
    rw [show (0 : ℝ) - 1 = -1 from by ring] at hL0
    have hmem := mul_eq_zero.mp hL0
    simpa using hmem
  rcases h2 0 hα0 with hall | ⟨s, -, t, -, hsign, hsignne⟩
  · apply hne
    funext u
    rw [Subsingleton.elim u 0, Pi.zero_apply]
    apply hall 0
    rw [Function.mem_support]
    simp [src1]
  · have hst : s = t := Subsingleton.elim s t
    rw [hst] at hsign hsignne
    have h0 : Real.sign (σ t) = 0 := by linarith [hsign]
    exact hsignne h0

private theorem decay_distinct : ∀ r, src1 r ≠ prod1 r := by
  intro r
  fin_cases r
  intro h
  have h0 := congrFun h 0
  simp [src1, prod1] at h0

private theorem decay_reactions : Function.Injective fun r => (src1 r, prod1 r) := by
  intro a b _
  exact Subsingleton.elim a b

private def Kdecay : Fin 1 → (Fin 1 → ℝ≥0) → ℝ≥0 := fun _ c => c 0

private theorem Kdecay_kinetics : IsKinetics src1 Kdecay := by
  intro r c
  constructor
  · intro h s _
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0, Function.mem_support]
    have h' : 0 < c 0 := h
    exact h'.ne'
  · intro h
    change 0 < c 0
    have hmem : (0 : Fin 1) ∈ Function.support (src1 r) := by
      rw [Function.mem_support]
      simp [src1]
    have h0 := h hmem
    rw [Function.mem_support] at h0
    exact lt_of_le_of_ne' zero_le h0

private theorem Kdecay_weaklyMonotonic : IsWeaklyMonotonic src1 Kdecay := by
  refine ⟨Kdecay_kinetics, ?_⟩
  intro c c' r _ _
  constructor
  · intro hlt
    refine ⟨0, ?_, hlt⟩
    rw [Function.mem_support]
    simp [src1]
  · intro heq
    left
    intro s _
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0]
    exact heq

private theorem decay_injective : IsInjective src1 prod1 Kdecay :=
  (isConcordant_iff_forall_isInjective (Fin 1) (Fin 1) src1 prod1
    decay_distinct decay_reactions).1.mp concordant_single_decay Kdecay
    Kdecay_weaklyMonotonic

private def src3 : Fin 2 → Fin 2 → ℝ≥0 := !![1, 0; 0, 1]

private def prod3 : Fin 2 → Fin 2 → ℝ≥0 := !![0, 1; 1, 0]

private theorem mem_supp_src3 (r s : Fin 2) (hs : s ∈ Function.support (src3 r)) :
    s = r := by
  fin_cases r <;> fin_cases s
  · rfl
  · exfalso; simp [src3] at hs
  · exfalso; simp [src3] at hs
  · rfl

private theorem self_mem_supp_src3 (r : Fin 2) : r ∈ Function.support (src3 r) := by
  fin_cases r <;> rw [Function.mem_support] <;> simp [src3]

private theorem reversible_subspace_sum (σ : Fin 2 → ℝ)
    (hσ : σ ∈ stoichiometricSubspace src3 prod3) : σ 0 + σ 1 = 0 := by
  refine Submodule.span_induction (p := fun (σ : Fin 2 → ℝ) _ => σ 0 + σ 1 = 0)
    ?_ ?_ ?_ ?_ hσ
  · intro x hx
    obtain ⟨r, rfl⟩ := hx
    fin_cases r <;> simp [src3, prod3]
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply]
    linarith
  · intro a x _ hx
    simp only [Pi.smul_apply, smul_eq_mul]
    have h : a * (x 0 + x 1) = 0 := by rw [hx, mul_zero]
    rwa [mul_add] at h

private theorem concordant_reversible : IsConcordant src3 prod3 := by
  rintro ⟨α, σ, hL, hσS, hne, h1, h2⟩
  have hL0 := congrFun hL 0
  have hL1 := congrFun hL 1
  simp [coefficientMap, src3, prod3, Fin.sum_univ_two] at hL0 hL1
  have hα : α 0 = α 1 := by linarith
  by_cases ha : α 0 = 0
  · have ha1 : α 1 = 0 := by rwa [← hα]
    have hσ0 : σ 0 = 0 := by
      rcases h2 0 ha with hall | ⟨s, hs, t, ht, hsign, hne'⟩
      · exact hall 0 (self_mem_supp_src3 0)
      · rw [mem_supp_src3 0 s hs, mem_supp_src3 0 t ht] at hsign
        rw [mem_supp_src3 0 s hs] at hne'
        have h0 : Real.sign (σ 0) = 0 := by linarith [hsign]
        exact absurd h0 hne'
    have hσ1 : σ 1 = 0 := by
      rcases h2 1 ha1 with hall | ⟨s, hs, t, ht, hsign, hne'⟩
      · exact hall 1 (self_mem_supp_src3 1)
      · rw [mem_supp_src3 1 s hs, mem_supp_src3 1 t ht] at hsign
        rw [mem_supp_src3 1 s hs] at hne'
        have h0 : Real.sign (σ 1) = 0 := by linarith [hsign]
        exact absurd h0 hne'
    apply hne
    funext u
    fin_cases u
    · simpa using hσ0
    · simpa using hσ1
  · have ha1 : α 1 ≠ 0 := by rwa [← hα]
    obtain ⟨s, hs, hseq⟩ := h1 0 ha
    obtain ⟨t, ht, hteq⟩ := h1 1 ha1
    rw [mem_supp_src3 0 s hs] at hseq
    rw [mem_supp_src3 1 t ht] at hteq
    have hsum := reversible_subspace_sum σ hσS
    have hneg : σ 1 = -σ 0 := by linarith
    rw [hneg, Real.sign_neg] at hteq
    rw [← hα] at hteq
    have h0 : Real.sign (α 0) = 0 := by linarith [hseq, hteq]
    exact ha (Real.sign_eq_zero_iff.mp h0)

private theorem reversible_distinct : ∀ r, src3 r ≠ prod3 r := by
  intro r
  fin_cases r
  · intro h
    have h0 := congrFun h 0
    simp [src3, prod3] at h0
  · intro h
    have h0 := congrFun h 0
    simp [src3, prod3] at h0

private theorem reversible_reactions :
    Function.Injective fun r => (src3 r, prod3 r) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso
    have h2 := congrArg Prod.fst hab
    have h3 := congrFun h2 0
    simp [src3] at h3
  · exfalso
    have h2 := congrArg Prod.fst hab
    have h3 := congrFun h2 0
    simp [src3] at h3
  · rfl

private def Krev : Fin 2 → (Fin 2 → ℝ≥0) → ℝ≥0 := fun r c => c r

private theorem Krev_kinetics : IsKinetics src3 Krev := by
  intro r c
  constructor
  · intro h s hs
    rw [mem_supp_src3 r s hs, Function.mem_support]
    have h' : 0 < c r := h
    exact h'.ne'
  · intro h
    change 0 < c r
    have hmem := h (self_mem_supp_src3 r)
    rw [Function.mem_support] at hmem
    exact lt_of_le_of_ne' zero_le hmem

private theorem Krev_weaklyMonotonic : IsWeaklyMonotonic src3 Krev := by
  refine ⟨Krev_kinetics, ?_⟩
  intro c c' r _ _
  constructor
  · intro hlt
    have hlt' : c r < c' r := hlt
    exact ⟨r, self_mem_supp_src3 r, hlt'⟩
  · intro heq
    have heq' : c' r = c r := heq
    left
    intro s hs
    rw [mem_supp_src3 r s hs]
    exact heq'

private def crev : Fin 2 → ℝ≥0 := ![1, 1]

private theorem crev_pos : ∀ s, 0 < crev s := by
  intro s
  fin_cases s <;> simp [crev]

private theorem crev_equilibrium :
    speciesFormationRate src3 prod3 Krev crev = 0 := by
  funext s
  fin_cases s <;> simp [speciesFormationRate, coefficientMap, Krev, crev, src3, prod3,
    Fin.sum_univ_two]

private theorem reversible_unique_equilibrium (c' : Fin 2 → ℝ≥0)
    (hcompat : (fun s => (c' s : ℝ) - (crev s : ℝ)) ∈ stoichiometricSubspace src3 prod3)
    (hfc' : speciesFormationRate src3 prod3 Krev c' = 0) : c' = crev :=
  (isConcordant_iff_forall_isInjective (Fin 2) (Fin 2) src3 prod3
    reversible_distinct reversible_reactions).2.2 concordant_reversible Krev
    Krev_weaklyMonotonic crev c' hcompat (Or.inl crev_pos) crev_equilibrium hfc'

private def src2 : Fin 2 → Fin 3 → ℝ≥0 := !![1, 0, 0; 1, 0, 0]

private def prod2 : Fin 2 → Fin 3 → ℝ≥0 := !![0, 1, 0; 0, 0, 1]

private theorem branched_discordant : ¬ IsConcordant src2 prod2 := by
  intro hCon
  apply hCon
  refine ⟨0, ![0, 1, -1], ?_, ?_, ?_, ?_, ?_⟩
  · funext s
    simp [coefficientMap]
  · have hmem0 : (fun s => (prod2 0 s : ℝ) - (src2 0 s : ℝ)) ∈
        stoichiometricSubspace src2 prod2 :=
      Submodule.subset_span ⟨0, rfl⟩
    have hmem1 : (fun s => (prod2 1 s : ℝ) - (src2 1 s : ℝ)) ∈
        stoichiometricSubspace src2 prod2 :=
      Submodule.subset_span ⟨1, rfl⟩
    have heq : ![0, 1, -1] = (fun s => (prod2 0 s : ℝ) - (src2 0 s : ℝ)) -
        (fun s => (prod2 1 s : ℝ) - (src2 1 s : ℝ)) := by
      funext s
      fin_cases s <;> simp [src2, prod2, Pi.sub_apply, NNReal.coe_one,
        NNReal.coe_zero]
    rw [heq]
    exact Submodule.sub_mem _ hmem0 hmem1
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · intro r hr
    simp at hr
  · intro r _
    left
    intro s hs
    rw [Function.mem_support] at hs
    revert hs
    fin_cases r <;> fin_cases s <;> intro hs
    · simp
    · simp [src2] at hs
    · simp [src2] at hs
    · simp
    · simp [src2] at hs
    · simp [src2] at hs

private theorem branched_distinct : ∀ r, src2 r ≠ prod2 r := by
  intro r
  fin_cases r
  · intro h
    have h0 := congrFun h 0
    simp [src2, prod2] at h0
  · intro h
    have h0 := congrFun h 0
    simp [src2, prod2] at h0

private theorem branched_reactions :
    Function.Injective fun r => (src2 r, prod2 r) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso
    have h2 := congrArg Prod.snd hab
    have h3 := congrFun h2 1
    simp [prod2] at h3
  · exfalso
    have h2 := congrArg Prod.snd hab
    have h3 := congrFun h2 1
    simp [prod2] at h3
  · rfl

private theorem branched_noninjective_exists :
    ∃ K : Fin 2 → (Fin 3 → ℝ≥0) → ℝ≥0,
      IsWeaklyMonotonic src2 K ∧ ¬ IsInjective src2 prod2 K :=
  (isConcordant_iff_forall_isInjective (Fin 3) (Fin 2) src2 prod2
    branched_distinct branched_reactions).2.1 branched_discordant

end DomainsTest.Biology.Concordance
