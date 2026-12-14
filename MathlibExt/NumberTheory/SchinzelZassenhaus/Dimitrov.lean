/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/SchinzelZassenhaus.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `dimitrov` (manifest
`manifests/problems/dimitrov.toml`, rev 1, submitted by Zou Jinping).
Copyright 2026 Lean FRO, LLC.
Authors: Zou Jinping
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portion is the statement of `dimitrov`. ATLAS placed it in the namespace below,
recorded it as a wanted statement, and subsequently moved it to this module and supplied the
proof.
-/
module

public import Mathlib.NumberTheory.NumberField.House
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.SchinzelZassenhaus.Fekete
import MathlibExt.NumberTheory.SchinzelZassenhaus.Graeffe
import MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound
import MathlibExt.NumberTheory.SchinzelZassenhaus.IntegralSqrt
import MathlibExt.NumberTheory.SchinzelZassenhaus.Kronecker

/-!
# Dimitrov's proof of the Schinzel–Zassenhaus conjecture

Let `α` be a nonzero algebraic integer in a number field `K` that is not a root of unity, let
`H` be its house and let `d'` be the number of distinct arguments of its conjugates. Then
`H ^ (4 d') ≥ 2`, that is, `H ≥ 2 ^ (1 / (4 d'))`.

## Main results

* `MathlibExt.NumberTheory.SchinzelZassenhausWanted.NumberTheory.dimitrov`: Dimitrov's lower
  bound for the house.

## Implementation notes

The proof is by strong induction on the number of conjugates of `α`.

* If `c` and `-c` are both conjugates for some `c`, the conjugates are closed under negation
  (the minimal polynomial `p` over `ℚ` divides `p (-X)`). Then `α ^ 2` has fewer conjugates,
  its arguments number at most `d' / 2`, and its house is `H ^ 2`, so the induction hypothesis
  for `α ^ 2` gives the bound for `α`.
* Otherwise the squares of the conjugates are pairwise distinct. Let `P` be the minimal
  polynomial of `α` over `ℤ`, `P₂` and `P₄` its first two Graeffe transforms, and
  `Q = P₂* P₄*` the product of their reversals. Since `P₄ ≡ P₂ (mod 4)`, `Q` has a square root
  `f ∈ 1 + Xℤ⟦X⟧`, and `f² = ∏ (1 - b X)` over the multiset `B` of the `σ(α)²` and `σ(α)⁴`.
  If `H ^ (4 d') < 2`, the hedgehog spanned by `B` has at most `2 d'` directions and spikes of
  length at most `R = H ^ 4` with `R ^ (2 d') < 4`; Dubinin's bound, the Hankel determinant
  estimate and Kronecker's criterion make `f` rational, hence a polynomial. Then every
  element of `B` has even multiplicity, so squaring permutes the `σ(α)²`, all conjugates lie
  in the closed unit disc, and `α` is a root of unity by Kronecker's theorem.

## References

* Vesselin Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
  arXiv:1912.12545.
* James McKee and Chris Smyth, *Around the Unit Circle*, Springer, Universitext, 2021,
  Chapter 4, Theorem 4.1.
-/

open Polynomial NumberField Filter

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.Dimitrov

variable {K : Type*} [Field K] [NumberField K]

/-- Kronecker: a nonzero algebraic integer that is not a root of unity has a conjugate of
modulus greater than `1`. -/
private theorem exists_one_lt_norm {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0)
    (hfin : ¬ IsOfFinOrder α) : ∃ φ : K →+* ℂ, 1 < ‖φ α‖ := by
  by_contra h
  push Not at h
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ h0 hα h
  exact hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hpow⟩)

/-- The set of conjugates `σ α ∈ ℂ`. -/
private noncomputable def conjugates (α : K) : Finset ℂ := Finset.univ.image fun σ : K →+* ℂ => σ α

private theorem mem_conjugates {α : K} {z : ℂ} : z ∈ conjugates α ↔ ∃ σ : K →+* ℂ, σ α = z := by
  simp [conjugates]

private theorem conjugates_pow (α : K) (k : ℕ) :
    conjugates (α ^ k) = (conjugates α).image (· ^ k) := by
  ext z; simp [conjugates, map_pow]

private theorem coe_conjugates (α : K) : (conjugates α : Set ℂ) = (minpoly ℚ α).rootSet ℂ := by
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ α]
  ext z; simp [conjugates]

/-- The complex roots of the integer minimal polynomial are the conjugates, each once. -/
private theorem roots_minpoly {α : K} (hα : IsIntegral ℤ α) :
    ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots.Nodup ∧
      ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots.toFinset = conjugates α := by
  have hmap : (minpoly ℤ α).map (Int.castRingHom ℂ) = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map]
    congr 1
  rw [hmap]
  refine ⟨nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ α)), ?_⟩
  apply Finset.coe_injective
  rw [coe_conjugates]
  ext z
  simp [Polynomial.rootSet, Polynomial.aroots]

/-- The argument of `z ^ k` depends only on the argument of `z`. -/
private theorem arg_pow_eq {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (z ^ k).arg = (Complex.exp (z.arg * Complex.I) ^ k).arg := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.ofReal_pow]
  exact Complex.arg_real_mul _ (pow_pos (norm_pos_iff.2 hz) k)

private theorem image_arg_pow {S : Finset ℂ} (hS : (0 : ℂ) ∉ S) (k : ℕ) :
    S.image (fun z => (z ^ k).arg) =
      (S.image Complex.arg).image (fun θ : ℝ => (Complex.exp (θ * Complex.I) ^ k).arg) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z hz
  exact arg_pow_eq (fun h => hS (h ▸ hz)) k

private theorem card_image_arg_pow_le {S : Finset ℂ} (hS : (0 : ℂ) ∉ S) (k : ℕ) :
    (S.image (fun z => (z ^ k).arg)).card ≤ (S.image Complex.arg).card := by
  rw [image_arg_pow hS]; exact Finset.card_image_le

/-- If `S` is closed under negation, squaring at least halves the number of arguments. -/
private theorem two_mul_card_image_arg_sq_le {S : Finset ℂ} (hS : (0 : ℂ) ∉ S)
    (hneg : ∀ z ∈ S, -z ∈ S) :
    2 * (S.image (fun z => (z ^ 2).arg)).card ≤ (S.image Complex.arg).card := by
  rw [image_arg_pow hS]
  apply Finset.mul_card_image_le_card
  intro b hb
  obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.1 hθ
  have hz : z ≠ 0 := fun h => hS (h ▸ hzS)
  have hnz : -z ≠ 0 := neg_ne_zero.2 hz
  change 1 < _
  rw [Finset.one_lt_card]
  refine ⟨z.arg, Finset.mem_filter.2 ⟨hθ, rfl⟩, (-z).arg,
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (hneg z hzS), ?_⟩, ?_⟩
  · rw [← arg_pow_eq hnz, ← arg_pow_eq hz, neg_sq]
  · intro h
    have := (Complex.arg_eq_arg_iff hz hnz).1 h
    rw [norm_neg, div_self (by simpa using hz), one_mul] at this
    exact hz (by linear_combination this / 2)

/-- If `c` and `-c` are both conjugates of `α`, the conjugates are closed under negation. -/
private theorem neg_mem_conjugates {α : K} {c : ℂ} (hc : c ∈ conjugates α)
    (hc' : -c ∈ conjugates α) :
    ∀ z ∈ conjugates α, -z ∈ conjugates α := by
  have hS : ∀ w : ℂ, w ∈ conjugates α ↔ aeval w (minpoly ℚ α) = 0 := by
    intro w
    rw [← Finset.mem_coe, coe_conjugates, Polynomial.mem_rootSet]
    simp [minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) α)]
  set p := minpoly ℚ α with hp
  have hirr : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hmon : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hpc : p = minpoly ℚ c := minpoly.eq_of_irreducible_of_monic hirr ((hS c).1 hc) hmon
  set q := p.comp (-X) with hq
  have hqc : aeval c q = 0 := by
    rw [hq, Polynomial.aeval_comp]; simpa using (hS _).1 hc'
  have hdvd : p ∣ q := by rw [hpc]; exact minpoly.dvd ℚ c hqc
  obtain ⟨r, hr⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hq, natDegree_comp] at this
    simp only [natDegree_neg, natDegree_X, mul_one, natDegree_zero] at this
    exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) α)).ne' this
  have hdeg : q.natDegree = p.natDegree := by rw [hq, natDegree_comp]; simp
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hq0 hr
  have hrdeg : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [natDegree_mul hmon.ne_zero hr0, hdeg] at this
    omega
  intro z hz
  rw [hS]
  have : aeval z q = 0 := by
    rw [hr, map_mul, (hS z).1 hz, zero_mul]
  rw [hq, Polynomial.aeval_comp] at this
  simpa using this

private theorem reverse_X_sub_C' (r : ℂ) : (X - C r).reverse = 1 - C r * X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_C]
  have : reflect 1 (X : ℂ[X]) = 1 := by
    simp
  rw [this, pow_one]

private theorem reverse_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun r => X - C r).prod).reverse = (s.map fun r => 1 - C r * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (R := ℂ) 1
  | cons a s ih => simp [reverse_mul_of_domain, ih, reverse_X_sub_C']

private theorem reverse_eq_prod_roots {p : ℂ[X]} (hp : p.Monic) :
    p.reverse = (p.roots.map fun r => 1 - C r * X).prod := by
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
  exact reverse_prod_X_sub_C _

private theorem roots_one_sub_C_mul_X {b : ℂ} (hb : b ≠ 0) : (1 - C b * X).roots = {b⁻¹} := by
  have : (1 - C b * X : ℂ[X]) = C (-b) * (X - C b⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hb]; simp only [C_neg, map_one]; ring
  rw [this, roots_C_mul _ (neg_ne_zero.2 hb), roots_X_sub_C]

private theorem roots_prod_one_sub_C_mul_X {B : Multiset ℂ} (hB : ∀ b ∈ B, b ≠ 0) :
    ((B.map fun b => 1 - C b * X).prod).roots = B.map (·⁻¹) := by
  rw [roots_multiset_prod]
  · rw [Multiset.bind_map]
    trans B.bind fun b => {b⁻¹}
    · exact Multiset.bind_congr fun b hb' => roots_one_sub_C_mul_X (hB b hb')
    · simp [Multiset.bind_singleton]
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro b _ h
    have := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp at this

private theorem exists_sqrt_graeffe {P : ℤ[X]} (hP : P.Monic) :
    ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧
      f ^ 2 = (((graeffe P).reverse * (graeffe (graeffe P)).reverse : ℤ[X]) : PowerSeries ℤ) := by
  obtain ⟨hP₂, hdeg₂⟩ := graeffe_monic hP
  obtain ⟨hP₄, hdeg₄⟩ := graeffe_monic hP₂
  obtain ⟨D, hD⟩ := graeffe_graeffe_modEq_four hP
  set P₂ := graeffe P
  set P₄ := graeffe P₂
  set n := P₂.natDegree
  have hDn : D.coeff n = 0 := by
    have h := congrArg (fun p : ℤ[X] => p.coeff n) hD
    simp only [coeff_add] at h
    have h4 : P₄.coeff n = 1 := by rw [← hdeg₄]; exact hP₄.coeff_natDegree
    have h2 : P₂.coeff n = 1 := hP₂.coeff_natDegree
    have : (4 * D).coeff n = 4 * D.coeff n := by
      rw [show (4 : ℤ[X]) = C 4 from rfl, coeff_C_mul]
    omega
  have hrev : P₄.reverse = P₂.reverse + 4 * reflect n D := by
    rw [reverse, hdeg₄, hD, reflect_add, show (4 : ℤ[X]) = C 4 from rfl, reflect_C_mul]
    rfl
  refine exists_sqrt_of_eq_sq_add_four_mul _ P₂.reverse (P₂.reverse * reflect n D) ?_ ?_ ?_
  · rw [hrev]; ring
  · rw [coeff_zero_reverse]; exact hP₂.leadingCoeff
  · rw [mul_coeff_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, hDn, mul_zero]

private theorem map_reverse_of_monic {p : ℤ[X]} (hp : p.Monic) :
    p.reverse.map (Int.castRingHom ℂ) = (p.map (Int.castRingHom ℂ)).reverse := by
  rw [reverse, reverse, reflect_map, hp.natDegree_map]

private theorem map_reverse_graeffe {P : ℤ[X]} (hP : P.Monic) :
    ((graeffe P).reverse * (graeffe (graeffe P)).reverse).map (Int.castRingHom ℂ) =
      (((P.map (Int.castRingHom ℂ)).roots.map (· ^ 2) +
        (P.map (Int.castRingHom ℂ)).roots.map (· ^ 4)).map fun b => 1 - C b * X).prod := by
  have hP₂ := (graeffe_monic hP).1
  have hP₄ := (graeffe_monic hP₂).1
  rw [Polynomial.map_mul, map_reverse_of_monic hP₂, map_reverse_of_monic hP₄,
    reverse_eq_prod_roots (hP₂.map _), reverse_eq_prod_roots (hP₄.map _),
    graeffe_roots hP₂, graeffe_roots hP, Multiset.map_add, Multiset.prod_add]
  congr 3
  rw [Multiset.map_map]
  congr 1
  funext z
  simp only [Function.comp_apply]
  ring

private theorem exists_polynomial_of_hedgehog (B : Multiset ℂ) (hB0 : ∀ b ∈ B, b ≠ 0)
    (f : PowerSeries ℤ) (hf0 : PowerSeries.constantCoeff f = 1) (Q : ℤ[X])
    (hfQ : f ^ 2 = (Q : PowerSeries ℤ))
    (hQ : Q.map (Int.castRingHom ℂ) = (B.map fun b => 1 - C b * X).prod)
    (hV : ∃ δ > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : Fin N → ℂ,
      (∀ i, Metric.infDist (z i) (hedgehog B.toFinset) ≤ δ) →
        vandermondeAbs z ≤ q ^ (N * (N - 1) / 2)) :
    ∃ S : ℤ[X], f = (S : PowerSeries ℤ) := by
  have hf : (PowerSeries.map (Int.castRingHom ℂ) f) ^ 2 =
      (B.map fun b => (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)).prod := by
    rw [← map_pow, hfQ, ← Polynomial.polynomial_map_coe, hQ,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp
  have hk := eventually_det_hankelFin_eq_zero B hB0 f hf0 hf hV
  set b : ℕ → ℚ := fun n => ((PowerSeries.coeff (n + 1) f : ℤ) : ℚ) with hb
  have hkq : ∀ᶠ k in atTop, (Matrix.hankelFin k b).det = 0 := hk.mono fun k hk => by
    have : (Matrix.hankelFin k b).det =
        Int.castRingHom ℚ (Matrix.hankelFin k fun n => PowerSeries.coeff (n + 1) f).det := by
      rw [RingHom.map_det]
      rfl
    rw [this, hk, map_zero]
  obtain ⟨p, q, hq, hpq⟩ := exists_rational_of_eventually_det_hankelFin_eq_zero b hkq
  refine exists_polynomial_of_sq_eq_of_rational f Q hfQ (X * p + q) q hq ?_
  have hshift : PowerSeries.map (Int.castRingHom ℚ) f =
      PowerSeries.X * PowerSeries.mk b + 1 := by
    have hmk : (PowerSeries.mk fun n =>
        PowerSeries.coeff (n + 1) (PowerSeries.map (Int.castRingHom ℚ) f)) = PowerSeries.mk b := by
      ext n
      simp [hb, PowerSeries.coeff_map]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const (PowerSeries.map _ f)]
    rw [hmk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, map_one, map_one]
  rw [hshift, mul_add, mul_one, mul_left_comm, hpq]
  simp

private theorem even_count_of_sq_eq (B : Multiset ℂ) (hB0 : ∀ b ∈ B, b ≠ 0) (Q S : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℂ) = (B.map fun b => 1 - C b * X).prod) (hS : S ^ 2 = Q) :
    ∀ b, Even (B.count b) := by
  have h := roots_prod_one_sub_C_mul_X hB0
  rw [← hQ, ← hS, Polynomial.map_pow, roots_pow] at h
  intro b
  rw [← Multiset.count_map_eq_count' (·⁻¹) B inv_injective b, ← h, Multiset.count_nsmul]
  exact even_two_mul _

private theorem norm_le_one_of_even_count (M : Multiset ℂ) (hnod : (M.map (· ^ 2)).Nodup)
    (heven : ∀ b, Even ((M.map (· ^ 2) + M.map (· ^ 4)).count b)) : ∀ c ∈ M, ‖c‖ ≤ 1 := by
  classical
  set T := M.map (· ^ 2) with hT
  have hsub : T.toFinset ⊆ T.toFinset.image (· ^ 2) := by
    intro b hb
    rw [Multiset.mem_toFinset] at hb
    have h1 : T.count b = 1 := Multiset.count_eq_one_of_mem hnod hb
    have h := heven b
    rw [Multiset.count_add, h1] at h
    have h4 : 0 < (M.map (· ^ 4)).count b := by
      obtain ⟨k, hk⟩ := h
      omega
    rw [Multiset.count_pos] at h4
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h4
    exact Finset.mem_image.2 ⟨c ^ 2, Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hc),
      by ring⟩
  have heq := Finset.eq_of_subset_of_card_le hsub Finset.card_image_le
  have hclosed : ∀ t ∈ T.toFinset, t ^ 2 ∈ T.toFinset := fun t ht => by
    rw [heq]; exact Finset.mem_image_of_mem _ ht
  intro c hc
  have hcT : c ^ 2 ∈ T.toFinset := Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hc)
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image T.toFinset (‖·‖) ⟨_, hcT⟩
  have h0 : ‖t₀‖ ^ 2 ≤ ‖t₀‖ := by rw [← norm_pow]; exact hmax _ (hclosed _ ht₀)
  have h1 : ‖t₀‖ ≤ 1 := by nlinarith [norm_nonneg t₀]
  have h2 := hmax _ hcT
  rw [norm_pow] at h2
  nlinarith [norm_nonneg c]

/-- Dimitrov's argument for a monic integer polynomial whose squared roots are distinct and
whose house is small: all roots lie in the closed unit disc. -/
private theorem norm_le_one_of_house_small {P : ℤ[X]} (hP : P.Monic)
    (hM0 : ∀ c ∈ (P.map (Int.castRingHom ℂ)).roots, c ≠ 0)
    (hne : (P.map (Int.castRingHom ℂ)).roots ≠ 0)
    (hnod : ((P.map (Int.castRingHom ℂ)).roots.map (· ^ 2)).Nodup) {H : ℝ} (hH1 : 1 ≤ H)
    (hHM : ∀ c ∈ (P.map (Int.castRingHom ℂ)).roots, ‖c‖ ≤ H) {d : ℕ}
    (hd : ((P.map (Int.castRingHom ℂ)).roots.toFinset.image Complex.arg).card ≤ d)
    (hsmall : H ^ (4 * d) < 2) : ∀ c ∈ (P.map (Int.castRingHom ℂ)).roots, ‖c‖ ≤ 1 := by
  classical
  set M := (P.map (Int.castRingHom ℂ)).roots with hM
  obtain ⟨f, hf0, hfQ⟩ := exists_sqrt_graeffe hP
  have hQ := map_reverse_graeffe hP
  rw [← hM] at hQ
  set B := M.map (· ^ 2) + M.map (· ^ 4) with hB
  have hmemB : ∀ b ∈ B, ∃ c ∈ M, b = c ^ 2 ∨ b = c ^ 4 := by
    intro b hb
    rcases Multiset.mem_add.1 hb with h | h <;> obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h
    · exact ⟨c, hc, Or.inl rfl⟩
    · exact ⟨c, hc, Or.inr rfl⟩
  have hB0 : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    obtain ⟨c, hc, rfl | rfl⟩ := hmemB b hb <;> exact pow_ne_zero _ (hM0 c hc)
  obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have h0M : (0 : ℂ) ∉ M.toFinset := fun h => hM0 0 (Multiset.mem_toFinset.1 h) rfl
  have hV := hedgehog_vandermonde_bound B.toFinset
    ⟨c₀ ^ 2, Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hc₀)))⟩
    (fun b hb => hB0 b (Multiset.mem_toFinset.1 hb)) (H ^ 4) ?_ (2 * d) ?_ ?_
  · obtain ⟨S, hS⟩ := exists_polynomial_of_hedgehog B hB0 f hf0 _ hfQ hQ hV
    have hSQ : S ^ 2 = (graeffe P).reverse * (graeffe (graeffe P)).reverse := by
      apply Polynomial.coe_injective ℤ
      rw [Polynomial.coe_pow, ← hS, hfQ]
    exact norm_le_one_of_even_count M hnod (even_count_of_sq_eq B hB0 _ S hQ hSQ)
  · intro b hb
    obtain ⟨c, hc, rfl | rfl⟩ := hmemB b (Multiset.mem_toFinset.1 hb)
    · rw [norm_pow]
      calc ‖c‖ ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hHM c hc) 2
        _ ≤ H ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHM c hc) 4
  · have hsub : B.toFinset.image Complex.arg ⊆
        M.toFinset.image (fun z => (z ^ 2).arg) ∪ M.toFinset.image (fun z => (z ^ 4).arg) := by
      intro θ hθ
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hθ
      obtain ⟨c, hc, rfl | rfl⟩ := hmemB b (Multiset.mem_toFinset.1 hb)
      · exact Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun z => (z ^ 2).arg) (Multiset.mem_toFinset.2 hc))
      · exact Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun z => (z ^ 4).arg) (Multiset.mem_toFinset.2 hc))
    calc (B.toFinset.image Complex.arg).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ d + d := add_le_add ((card_image_arg_pow_le h0M 2).trans hd)
          ((card_image_arg_pow_le h0M 4).trans hd)
      _ = 2 * d := by ring
  · have h0 : 0 ≤ H ^ (4 * d) := pow_nonneg (by linarith) _
    calc (H ^ 4) ^ (2 * d) = (H ^ (4 * d)) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ < 4 := by nlinarith

private theorem two_le_house_pow (n : ℕ) : ∀ α : K, (conjugates α).card = n → IsIntegral ℤ α →
    α ≠ 0 → ¬ IsOfFinOrder α → 2 ≤ house α ^ (4 * ((conjugates α).image Complex.arg).card) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α hn hα h0 hfin
  have hH1 : 1 ≤ house α := one_le_house_of_isIntegral hα h0
  have h0S : (0 : ℂ) ∉ conjugates α := by
    intro h
    obtain ⟨σ, hσ⟩ := mem_conjugates.1 h
    exact h0 ((map_eq_zero σ).1 hσ)
  by_cases hA : ∃ c ∈ conjugates α, -c ∈ conjugates α
  · obtain ⟨c, hc, hc'⟩ := hA
    have hneg := neg_mem_conjugates hc hc'
    have hc0 : c ≠ 0 := fun h => h0S (h ▸ hc)
    have hlt : (conjugates (α ^ 2)).card < n := by
      rw [conjugates_pow, ← hn]
      refine lt_of_le_of_ne Finset.card_image_le fun h => ?_
      have hinj := Finset.card_image_iff.1 h
      have : c = -c := hinj hc hc' (by simp)
      exact hc0 (by linear_combination this / 2)
    have hfin2 : ¬ IsOfFinOrder (α ^ 2) := by
      intro h
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * m, by omega, by rw [pow_mul]; exact hm1⟩)
    have hih := ih _ hlt (α ^ 2) rfl (hα.pow 2) (pow_ne_zero 2 h0) hfin2
    rw [house_pow, conjugates_pow, Finset.image_image, ← pow_mul] at hih
    have hhalf := two_mul_card_image_arg_sq_le h0S hneg
    refine hih.trans (pow_le_pow_right₀ hH1 ?_)
    have : (Complex.arg ∘ fun z : ℂ => z ^ 2) = fun z => (z ^ 2).arg := rfl
    rw [this]
    omega
  · push Not at hA
    by_contra hlt
    push Not at hlt
    obtain ⟨φ₀, hφ₀⟩ := exists_one_lt_norm hα h0 hfin
    obtain ⟨hnod, hset⟩ := roots_minpoly hα
    have hmemM : ∀ z, z ∈ ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots ↔ z ∈ conjugates α := by
      intro z; rw [← hset, Multiset.mem_toFinset]
    have hφM : φ₀ α ∈ ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots :=
      (hmemM _).2 (mem_conjugates.2 ⟨φ₀, rfl⟩)
    have key := norm_le_one_of_house_small (minpoly.monic hα)
      (fun c hc h => h0S (h ▸ (hmemM c).1 hc)) (fun h => by simp [h] at hφM)
      (hnod.map_on fun x hx y hy hxy => ?_) hH1
      (fun c hc => by
        obtain ⟨σ, rfl⟩ := mem_conjugates.1 ((hmemM c).1 hc)
        exact norm_embedding_le_house α σ)
      (by rw [hset]) hlt
    · exact absurd (key _ hφM) (not_le.2 hφ₀)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy with h | h
      · exact h
      · exact absurd (h ▸ (hmemM x).1 hx) (hA y ((hmemM y).1 hy))

end MathlibExt.NumberTheory.SchinzelZassenhaus.Dimitrov

namespace MathlibExt.NumberTheory.SchinzelZassenhausWanted.NumberTheory

open MathlibExt.NumberTheory.SchinzelZassenhaus.Dimitrov

set_option linter.dupNamespace false in
/-- **Dimitrov's lower bound for the house of an algebraic integer.** Let $K$ be a number field
and let $\alpha \in K$ be a nonzero algebraic integer that is not a root of unity. Let $d'$ be
the number of distinct values of the argument $\arg \sigma(\alpha)$ as $\sigma$ ranges over the
ring homomorphisms $K \to \mathbb{C}$. Then the house of $\alpha$, the maximum of
$|\sigma(\alpha)|$ over these $\sigma$, is at least $2^{1/(4d')}$.

Source: James McKee and Chris Smyth, *Around the Unit Circle*, Chapter 4, Theorem 4.1;
V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*, arXiv:1912.12545v1
(28 December 2019), Theorem 1, which states that the house of a root of a monic irreducible
non-cyclotomic $P \in \mathbb{Z}[X]$ of degree $n > 1$ is at least $2^{1/(4n)}$, and which the
paper presents as its proof of the Schinzel–Zassenhaus conjecture; Theorem 1 states the bound
with the degree $n$ in place of $d'$. Annals of Mathematics lists the paper, as *The
Schinzel–Zassenhaus conjecture*, under "To appear in forthcoming issues" (listing read
11 December 2026). Lean statement via leanprover/lean-eval@38361be, problem `dimitrov`. -/
public theorem dimitrov {K : Type*} [Field K] [NumberField K]
    (α : K)
    (α_int : IsIntegral ℤ α)
    (α_ne_zero : α ≠ 0)
    (α_not_rootOfUnity : ¬ IsOfFinOrder α) :
    (2 : ℝ) ^ (1 / (4 * (Finset.univ.image fun σ : K →+* ℂ ↦ (σ α).arg).card) : ℝ) ≤
      NumberField.house α := by
  have himg : (Finset.univ.image fun σ : K →+* ℂ ↦ (σ α).arg) =
      (conjugates α).image Complex.arg := by
    rw [conjugates, Finset.image_image]; rfl
  rw [himg]
  set d := ((conjugates α).image Complex.arg).card with hd
  have h := two_le_house_pow _ α rfl α_int α_ne_zero α_not_rootOfUnity
  rw [← hd] at h
  obtain ⟨φ₀, -⟩ := exists_one_lt_norm α_int α_ne_zero α_not_rootOfUnity
  have hd0 : d ≠ 0 := by
    rw [hd, Finset.card_ne_zero]
    exact ⟨_, Finset.mem_image_of_mem _ (mem_conjugates.2 ⟨φ₀, rfl⟩)⟩
  have hH0 := NumberField.house_nonneg α
  calc (2 : ℝ) ^ (1 / (4 * d) : ℝ) ≤ (house α ^ (4 * d)) ^ (((4 * d : ℕ) : ℝ)⁻¹) := by
        rw [one_div]; push_cast
        exact Real.rpow_le_rpow (by norm_num) h (by positivity)
    _ = house α := Real.pow_rpow_inv_natCast hH0 (by omega)

end MathlibExt.NumberTheory.SchinzelZassenhausWanted.NumberTheory
