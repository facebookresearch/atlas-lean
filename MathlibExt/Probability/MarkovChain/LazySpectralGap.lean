/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordinary spectral gap under lazification

Centering identifies the variance-normalized Dirichlet quotient with one minus the signed
Rayleigh quotient. Lazification sends each signed quotient `q` to `(1 + q) / 2`, which is
nonnegative. Thus the lazy chain's ordinary and absolute gaps both equal half the original
**ordinary** gap. These variational identities do not require irreducibility.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017:
  §12.2, (12.6)–(12.7), and Exercise 12.3 for the distinction between gaps and the effect of
  laziness; Lemma 13.7 and Remark 13.8 for the variational formula and centering.
-/

public section

open Matrix ProbabilityTheory
open MathlibExt.Probability.DirichletForm

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S]

private noncomputable def center (π f : S → ℝ) (x : S) : ℝ :=
  f x - ∑ y, π y * f y

private theorem center_mean_zero {π : S → ℝ} (hπ₁ : ∑ x, π x = 1) (f : S → ℝ) :
    ∑ x, π x * center π f x = 0 := by
  simp only [center, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ₁, one_mul, sub_self]

private theorem center_sub (π f : S → ℝ) (x y : S) :
    center π f x - center π f y = f x - f y := by
  unfold center
  ring

private theorem variance_of_mean_zero {π f : S → ℝ} (hπ₁ : ∑ x, π x = 1)
    (hf : ∑ x, π x * f x = 0) : weightedVariance π f = weightedPairing π f f := by
  have expand (x y : S) : (f x - f y) ^ 2 * (π x * π y) =
      π y * (π x * f x * f x) + π x * (π y * f y * f y) -
        2 * ((π x * f x) * (π y * f y)) := by ring
  simp only [weightedVariance, weightedPairing_eq_sum, expand, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hπ₁, hf]
  ring

private theorem self_pairing_pos {π f : S → ℝ} (hπ : ∀ x, 0 < π x) (hf : f ≠ 0) :
    0 < weightedPairing π f f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  simp only [weightedPairing_eq_sum, mul_assoc, ← pow_two]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hπ y).le (sq_nonneg _))
    ⟨x, Finset.mem_univ _, mul_pos (hπ x) (sq_pos_of_ne_zero hx)⟩

private theorem mean_zero_nonempty [Nontrivial S] {π : S → ℝ} (hπ₁ : ∑ x, π x = 1) :
    Nonempty (MeanZeroVector π) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f (x : S) : ℝ := if x = a then 1 else 0
  refine ⟨⟨center π f, ?_, center_mean_zero hπ₁ f⟩⟩
  intro h
  have heq := center_sub π f a b
  rw [h] at heq
  simp [f, hab.symm] at heq

private noncomputable def signedQuotient (π : S → ℝ) (P : Matrix S S ℝ)
    (f : MeanZeroVector π) : ℝ :=
  weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val

variable [DecidableEq S]

private theorem signedQuotient_bddAbove {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    BddAbove (Set.range (signedQuotient π P)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  unfold signedQuotient
  rw [div_le_iff₀ (self_pairing_pos hπ f.property.1), one_mul]
  exact (le_abs_self _).trans (abs_weightedPairing_mulVec_le (fun x => (hπ x).le) hP hrev f.val)

private theorem variance_quotient_range {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    (fun f => form π (P - 1) f f / weightedVariance π f) '' {f | weightedVariance π f ≠ 0} =
      Set.range (fun f : MeanZeroVector π => 1 - signedQuotient π P f) := by
  have quotient (f : MeanZeroVector π) :
      form π (P - 1) f.val f.val / weightedVariance π f.val = 1 - signedQuotient π P f := by
    rw [variance_of_mean_zero hπ₁ f.property.2, dirichletForm_eq_weightedPairing_sub hP hrev,
      sub_div, div_self (self_pairing_pos hπ f.property.1).ne']
    rfl
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    change weightedVariance π f ≠ 0 at hf
    have hvar : weightedVariance π (center π f) = weightedVariance π f := by
      simp only [weightedVariance, center_sub]
    have hform : form π (P - 1) (center π f) (center π f) = form π (P - 1) f f := by
      rw [form_sub_one π (sum_row_of_mem_rowStochastic hP),
        form_sub_one π (sum_row_of_mem_rowStochastic hP)]
      simp only [center_sub]
    have hc : center π f ≠ 0 := by
      intro hz
      apply hf
      rw [← hvar, hz]
      simp [weightedVariance]
    let g : MeanZeroVector π := ⟨center π f, hc, center_mean_zero hπ₁ f⟩
    exact ⟨g, (quotient g).symm.trans (congrArg₂ (· / ·) hform hvar)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.val, by
      change weightedVariance π f.val ≠ 0
      rw [variance_of_mean_zero hπ₁ f.property.2]
      exact (self_pairing_pos hπ f.property.1).ne', quotient f⟩

private theorem ordinary_gap_eq [Nontrivial S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    spectralGap π (fun x => (hπ x).le) hπ₁ P = 1 - signedRayleighSup π P := by
  rw [spectralGap, variance_quotient_range hπ hπ₁ hP hrev, signedRayleighSup_eq_sSup]
  let q := signedQuotient π P
  change sInf (Set.range (fun f => 1 - q f)) = 1 - sSup (Set.range q)
  have hbdd : BddAbove (Set.range q) := signedQuotient_bddAbove hπ hP hrev
  have : Nonempty (MeanZeroVector π) := mean_zero_nonempty hπ₁
  apply le_antisymm
  · suffices sSup (Set.range q) ≤ 1 - sInf (Set.range (fun f => 1 - q f)) by linarith
    obtain ⟨b, hb⟩ := hbdd
    have hbelow : BddBelow (Set.range (fun f => 1 - q f)) := by
      refine ⟨1 - b, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact sub_le_sub_left (hb (Set.mem_range_self f)) 1
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    have hf := csInf_le hbelow (Set.mem_range_self f)
    linarith
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    exact sub_le_sub_left (le_csSup hbdd (Set.mem_range_self f)) 1

private theorem signedQuotient_lazy {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (f : MeanZeroVector π) :
    signedQuotient π (lazyTransition P) f = (1 + signedQuotient π P f) / 2 := by
  have hne := (self_pairing_pos hπ f.property.1).ne'
  simp only [signedQuotient, weightedPairing_lazyTransition_mulVec, mul_div_assoc, add_div,
    div_self hne]
  ring

private theorem signedRayleighSup_lazy [Nontrivial S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (hL : lazyTransition P ∈ rowStochastic ℝ S) (hLrev : IsDetailedBalance π (lazyTransition P)) :
    signedRayleighSup π (lazyTransition P) = (1 + signedRayleighSup π P) / 2 := by
  simp only [signedRayleighSup_eq_sSup]
  let q := signedQuotient π P
  let qL := signedQuotient π (lazyTransition P)
  change sSup (Set.range qL) = (1 + sSup (Set.range q)) / 2
  have : Nonempty (MeanZeroVector π) := mean_zero_nonempty hπ₁
  have hbdd : BddAbove (Set.range q) := signedQuotient_bddAbove hπ hP hrev
  have hbddL : BddAbove (Set.range qL) := signedQuotient_bddAbove hπ hL hLrev
  have hlazy (f : MeanZeroVector π) : qL f = (1 + q f) / 2 := signedQuotient_lazy hπ f
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    rw [hlazy]
    have hf := le_csSup hbdd (Set.mem_range_self f)
    linarith
  · suffices sSup (Set.range q) ≤ 2 * sSup (Set.range qL) - 1 by linarith
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    have hf := le_csSup hbddL (Set.mem_range_self f)
    rw [hlazy] at hf
    linarith

/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the ordinary Dirichlet gap is one minus the signed Rayleigh
supremum on nonzero mean-zero functions. On the lazy matrix `(I + P)/2`, the absolute and
ordinary gaps agree and equal half the original ordinary gap. -/
theorem spectralGap_eq_and_lazy [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    let γ := DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P
    let lazyP : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)
    γ = 1 - signedRayleighSup π P ∧
      absoluteGap π lazyP = DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP ∧
      absoluteGap π lazyP = γ / 2 := by
  dsimp only
  rw [← lazyTransition_eq]
  have hπ₀ (x : S) : 0 ≤ π x := (hπ x).le
  obtain ⟨hL, hLrev⟩ :
      lazyTransition P ∈ rowStochastic ℝ S ∧ IsDetailedBalance π (lazyTransition P) := by
    rw [lazyTransition_eq]
    exact PoincareMixing.lazy_mem_rowStochastic_and_detailedBalance hP hrev
  have habs : absoluteGap π (lazyTransition P) = 1 - signedRayleighSup π (lazyTransition P) := by
    rw [absoluteGap_eq_one_sub, contractionFactor_eq_sSup, signedRayleighSup_eq_sSup]
    simp only [absRayleigh_lazyTransition_eq hπ₀ hP hrev]
  refine ⟨ordinary_gap_eq hπ hπ₁ hP hrev, habs.trans (ordinary_gap_eq hπ hπ₁ hL hLrev).symm, ?_⟩
  rw [habs, signedRayleighSup_lazy hπ hπ₁ hP hrev hL hLrev, ordinary_gap_eq hπ hπ₁ hP hrev]
  ring

end MathlibExt.Probability.AbsoluteSpectralGap
