/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity

/-!
# Oesterlé's partial Euler products on `Re s > 1/2`

Under Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, the partial Euler product
`G(U, s) = ∏_{p<U} G_p(s)` is holomorphic on `Re s > 1/2`, nonzero at `s = 1`, and bounded on every
half-plane `Re s ≥ a` with `a > 1/2`
(`MetaMathlibExt.OesterleFundamentalIdentity.partialEuler_holomorphic`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex

variable {α β α' β' : ℕ → ℂ}

-- For `Re s ≥ b > 1/2` and `‖a‖ ≤ √p`, `‖a p^{-s}‖ ≤ p^{1/2 - b} < 1`.
private lemma norm_coeff_mul_cpow_le_of_le {a : ℂ} {p : ℕ} (hp : p.Prime) (ha : ‖a‖ ≤ √p)
    {b : ℝ} (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (1 / 2 - b) ∧ (p : ℝ) ^ (1 / 2 - b) < 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨(norm_coeff_mul_cpow_le hp ha s).trans
      (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)),
    Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)⟩

private lemma one_add_ne_zero {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) : 1 + x ≠ 0 := by
  intro h
  have : x = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hx
  linarith

private lemma one_sub_le_norm_one_add (x : ℂ) : 1 - ‖x‖ ≤ ‖1 + x‖ := by
  have h := norm_sub_le (1 + x) x
  rw [add_sub_cancel_right, norm_one] at h
  linarith

-- The bound `‖G_p(s)‖ ≤ ((1 + r) / (1 - r))²`, `r = p^{1/2 - b}`, on `Re s ≥ b > 1/2`, together
-- with the nonvanishing of the denominator.
private lemma eulerFactor_bound
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) {b : ℝ} (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    (1 + α' p * (p : ℂ) ^ (-s)) * (1 + β' p * (p : ℂ) ^ (-s)) ≠ 0 ∧
      ‖eulerFactor α β α' β' p s‖ ≤
        (1 + (p : ℝ) ^ (1 / 2 - b)) ^ 2 / (1 - (p : ℝ) ^ (1 / 2 - b)) ^ 2 := by
  obtain ⟨ha, hb', ha', hb''⟩ := hC2 p hp
  set r := (p : ℝ) ^ (1 / 2 - b)
  obtain ⟨h1, hr⟩ := norm_coeff_mul_cpow_le_of_le hp ha hb hs
  have h2 := (norm_coeff_mul_cpow_le_of_le hp hb' hb hs).1
  have h3 := (norm_coeff_mul_cpow_le_of_le hp ha' hb hs).1
  have h4 := (norm_coeff_mul_cpow_le_of_le hp hb'' hb hs).1
  have hden : (1 + α' p * (p : ℂ) ^ (-s)) * (1 + β' p * (p : ℂ) ^ (-s)) ≠ 0 :=
    mul_ne_zero (one_add_ne_zero h3 hr) (one_add_ne_zero h4 hr)
  refine ⟨hden, ?_⟩
  have hr0 : 0 ≤ r := by positivity
  have hnum : ‖(1 + α p * (p : ℂ) ^ (-s)) * (1 + β p * (p : ℂ) ^ (-s))‖ ≤ (1 + r) ^ 2 := by
    rw [norm_mul, sq]
    have e1 : ‖1 + α p * (p : ℂ) ^ (-s)‖ ≤ 1 + r :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have e2 : ‖1 + β p * (p : ℂ) ^ (-s)‖ ≤ 1 + r :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    exact mul_le_mul e1 e2 (norm_nonneg _) (by linarith)
  have hdenle : (1 - r) ^ 2 ≤ ‖(1 + α' p * (p : ℂ) ^ (-s)) * (1 + β' p * (p : ℂ) ^ (-s))‖ := by
    rw [norm_mul, sq]
    have e1 : 1 - r ≤ ‖1 + α' p * (p : ℂ) ^ (-s)‖ :=
      le_trans (by linarith) (one_sub_le_norm_one_add _)
    have e2 : 1 - r ≤ ‖1 + β' p * (p : ℂ) ^ (-s)‖ :=
      le_trans (by linarith) (one_sub_le_norm_one_add _)
    exact mul_le_mul e1 e2 (by linarith) (norm_nonneg _)
  rw [eulerFactor, norm_div]
  exact div_le_div₀ (by positivity) hnum (by nlinarith) hdenle

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {s : ℂ}
    (h : ∀ i ∈ S, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun z => ∏ i ∈ S, f i z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_eulerFactor
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z => eulerFactor α β α' β' p z) s := by
  have hden := (eulerFactor_bound hC2 hp (b := s.re) hs le_rfl).1
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hp.ne_zero))
  unfold eulerFactor
  exact (((differentiableAt_const _).add ((differentiableAt_const _).mul hpow)).mul
    ((differentiableAt_const _).add ((differentiableAt_const _).mul hpow))).div
    (((differentiableAt_const _).add ((differentiableAt_const _).mul hpow)).mul
      ((differentiableAt_const _).add ((differentiableAt_const _).mul hpow))) hden

/-- **Oesterlé's partial Euler products on `Re s > 1/2`.** Let `α_p, β_p, α'_p, β'_p` be complex
numbers with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime `p` (Oesterlé's condition (C2)),
let `G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` and, for a
real number `U`, `G(U, s) = ∏_{p<U} G_p(s)`. Then
1. `G(U, ·)` is holomorphic on the half-plane `Re s > 1/2`;
2. `G(U, 1) ≠ 0`;
3. for every `a > 1/2`, `G(U, ·)` is bounded on the half-plane `Re s ≥ a`.

On `Re s > 1/2` each `|α'_p p^{-s}|, |β'_p p^{-s}| ≤ p^{1/2 - Re s} < 1`, so the denominators do
not vanish; at `s = 1` also `|α_p p^{-1}|, |β_p p^{-1}| ≤ p^{-1/2} < 1`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the holomorphy of `G(U, s)` used
for the residue evaluation of `J(U)`). -/
theorem partialEuler_holomorphic
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) :
    DifferentiableOn ℂ (partialEuler α β α' β' U) {s | 1 / 2 < s.re} ∧
      partialEuler α β α' β' U 1 ≠ 0 ∧
      ∀ a : ℝ, 1 / 2 < a → ∃ B : ℝ, ∀ s : ℂ, a ≤ s.re → ‖partialEuler α β α' β' U s‖ ≤ B := by
  refine ⟨fun s hs => ?_, ?_, fun a ha => ?_⟩
  · unfold partialEuler
    exact (differentiableAt_finset_prod _ fun p hp =>
      differentiableAt_eulerFactor hC2 (Finset.mem_filter.1 hp).2 hs).differentiableWithinAt
  · unfold partialEuler
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    obtain ⟨ha, hb, -, -⟩ := hC2 p hp'
    have h1 : (1 : ℝ) / 2 < (1 : ℂ).re := by norm_num
    have hden := (eulerFactor_bound hC2 hp' h1 le_rfl).1
    obtain ⟨e1, hr⟩ := norm_coeff_mul_cpow_le_of_le hp' ha h1 le_rfl
    have e2 := (norm_coeff_mul_cpow_le_of_le hp' hb h1 le_rfl).1
    unfold eulerFactor
    exact div_ne_zero (mul_ne_zero (one_add_ne_zero e1 hr) (one_add_ne_zero e2 hr)) hden
  · refine ⟨∏ p ∈ (Finset.range ⌈U⌉₊).filter Nat.Prime,
      (1 + (p : ℝ) ^ (1 / 2 - a)) ^ 2 / (1 - (p : ℝ) ^ (1 / 2 - a)) ^ 2, fun s hs => ?_⟩
    unfold partialEuler
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun p hp => (eulerFactor_bound hC2 (Finset.mem_filter.1 hp).2 ha hs).2)

end OesterleFundamentalIdentity
end MetaMathlibExt
