/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Polynomial magnitudes on concentric circles -/

public section

open Complex
open scoped ComplexConjugate

namespace Polynomial

private noncomputable def dil (r : ℝ) (P : ℂ[X]) := P.comp (C (r : ℂ) * X)

private lemma deg_dil {r : ℝ} (hr : 0 < r) (P : ℂ[X]) : (dil r P).natDegree = P.natDegree := by
  simp [dil, natDegree_comp, natDegree_C_mul (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma lc_dil {r : ℝ} (hr : 0 < r) (P : ℂ[X]) :
    (dil r P).leadingCoeff = P.leadingCoeff * (r : ℂ) ^ P.natDegree := by
  rw [dil, leadingCoeff_comp (by simp [natDegree_C_mul (Complex.ofReal_ne_zero.mpr hr.ne')])]
  simp [leadingCoeff_mul]

private lemma deg_eq_of_cross {a b : ℝ} (ha : 0 < a) (hab : a < b) {P Q : ℂ[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (he : dil a P * dil b Q = dil b P * dil a Q) :
    P.degree = Q.degree := by
  have h := congrArg leadingCoeff he
  simp only [leadingCoeff_mul, lc_dil ha, lc_dil (ha.trans hab)] at h
  have h' : (a : ℂ)^P.natDegree * (b : ℂ)^Q.natDegree =
      (b : ℂ)^P.natDegree * (a : ℂ)^Q.natDegree := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
    linear_combination h
  have hreal : a^P.natDegree * b^Q.natDegree = b^P.natDegree * a^Q.natDegree := by exact_mod_cast h'
  have heq : (b/a)^P.natDegree = (b/a)^Q.natDegree := by
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ ha.ne') (pow_ne_zero _ ha.ne')]
    linarith
  rw [degree_eq_natDegree hp, degree_eq_natDegree hq,
    (pow_right_strictMono₀ ((one_lt_div ha).mpr hab)).injective heq]

private lemma proportional_of_cross {a b : ℝ} (ha : 0 < a) (hab : a < b) {P Q : ℂ[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (he : dil a P * dil b Q = dil b P * dil a Q) :
    ∃ c : ℂ, P = C c * Q := by
  let c := P.leadingCoeff / Q.leadingCoeff
  have hh : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have hl : (C c * Q).leadingCoeff = P.leadingCoeff := by
    simp [leadingCoeff_mul, c, leadingCoeff_ne_zero.mpr hq]
  have hd := deg_eq_of_cross ha hab hp hq he
  have hd' : P.degree = (C c * Q).degree := by simp [degree_mul, hh, hd]
  -- Subtract the multiple that cancels the leading term. Any nonzero remainder would have
  -- to have the same degree again, since it satisfies the same dilation identity.
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hf : dil a (P - C c * Q) * dil b Q = dil b (P - C c * Q) * dil a Q := by
    simp only [dil, sub_comp, mul_comp, C_comp] at he ⊢; linear_combination he
  exact (degree_sub_lt_left hd' hp hl.symm).ne ((deg_eq_of_cross ha hab hn hq hf).trans hd.symm)

private lemma reflected_product {r : ℝ} (hr : 0 < r) {P Q : ℂ[X]} {d : ℕ}
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) (s : Finset ℂ) (hs : 2 * d < s.card)
    (hsr : ∀ z ∈ s, ‖z‖ = r) (he : ∀ z ∈ s, ‖P.eval z‖ = ‖Q.eval z‖) :
    P * reflect d (dil (r^2) (P.map (starRingEnd ℂ))) =
      Q * reflect d (dil (r^2) (Q.map (starRingEnd ℂ))) := by
  let D (f : ℂ[X]) := dil (r^2) (f.map (starRingEnd ℂ))
  have hd (f : ℂ[X]) (hf : f.natDegree ≤ d) : (D f).natDegree ≤ d := by
    exact (deg_dil (sq_pos_of_pos hr) _).le.trans (natDegree_map_le.trans hf)
  have hv (f : ℂ[X]) (hf : f.natDegree ≤ d) (z : ℂ) (hz : ‖z‖ = r) :
      (reflect d (D f)).eval z * (z⁻¹)^d = conj (f.eval z) := by
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
    let := invertibleOfNonzero (inv_ne_zero hn)
    have ht := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d (D f) (hd f hf)
    have hi : (↑(r^2) : ℂ) * z⁻¹ = conj z := by
      rw [← hz, ofReal_pow, ← mul_conj']; field_simp
    simpa only [invOf_eq_inv, inv_inv, eval₂_id, D, dil, eval_comp, eval_mul, eval_C, eval_X, hi,
      eval_map_apply] using ht
  have hdeg (f : ℂ[X]) (hf : f.natDegree ≤ d) : (f * reflect d (D f)).natDegree ≤ 2 * d := by
    calc
      _ ≤ f.natDegree + (reflect d (D f)).natDegree := natDegree_mul_le
      _ ≤ d + d := Nat.add_le_add hf (natDegree_reflect_le.trans (max_le le_rfl (hd f hf)))
      _ = _ := (two_mul d).symm
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s _ ((max_le (hdeg P hp) (hdeg Q hq)).trans_lt hs)
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp ((hsr z hz).trans_ne hr.ne')
  apply mul_right_cancel₀ (pow_ne_zero d (inv_ne_zero hn))
  change (P * reflect d (D P)).eval z * _ = (Q * reflect d (D Q)).eval z * _
  rw [eval_mul, eval_mul, mul_assoc, mul_assoc, hv P hp z (hsr z hz), hv Q hq z (hsr z hz),
    mul_conj', mul_conj', he z hz]

/-- **Polynomial magnitude samples on two concentric circles.** Let $P,Q$ be complex polynomials
of degree at most $d$, and let $0<r<s$. On each of the two circles about zero of radii $r,s$,
choose a set of more than $2d$ distinct points. The magnitudes of $P$ and $Q$ agree on both
sample sets if and only if $P=cQ$ for a complex constant $c$ with $|c|=1$.

Source: proved here. -/
theorem norm_samples_two_circles_iff {P Q : ℂ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hq : Q.natDegree ≤ d) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (A B : Finset ℂ)
    (hA : 2 * d < A.card) (hB : 2 * d < B.card) (hAr : ∀ z ∈ A, ‖z‖ = r)
    (hBs : ∀ z ∈ B, ‖z‖ = s) :
    ((∀ z ∈ A, ‖P.eval z‖ = ‖Q.eval z‖) ∧ (∀ z ∈ B, ‖P.eval z‖ = ‖Q.eval z‖)) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ P = C c * Q := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have detect (f : ℂ[X]) (hd : f.natDegree ≤ d) (h : ∀ z ∈ A, f.eval z = 0) : f = 0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ A (by simpa using h)
      simp only [natDegree_zero]; omega
    by_cases hq₀ : Q = 0
    · subst Q; have h := detect P hp (by simpa using h₁); exact ⟨1, norm_one, by simp [h]⟩
    have hp₀ : P ≠ 0 := by
      intro h; subst P; apply hq₀ (detect Q hq ?_)
      intro z hz; simpa using (h₁ z hz).symm
    let U := P.map (starRingEnd ℂ)
    let V := Q.map (starRingEnd ℂ)
    let R (a : ℝ) (f : ℂ[X]) := reflect d (dil (a^2) f)
    have e₁ := reflected_product hr hp hq A hA hAr h₁
    have e₂ := reflected_product (hr.trans hrs) hp hq B hB hBs h₂
    change P * R r U = Q * R r V at e₁
    change P * R s U = Q * R s V at e₂
    -- Eliminate the original factors, leaving only the two reflected pairs.
    have e : R r U * R s V = R s U * R r V := by
      apply mul_left_cancel₀ hp₀
      linear_combination R s V * e₁ - R r V * e₂
    have hdeg (a : ℝ) (ha : 0 < a) (f : ℂ[X]) (hf : f.natDegree ≤ d) :
        (dil (a^2) f).natDegree ≤ d :=
      (deg_dil (sq_pos_of_pos ha) f).le.trans hf
    have hu : U.natDegree ≤ d := natDegree_map_le.trans hp
    have hv : V.natDegree ≤ d := natDegree_map_le.trans hq
    have ex : dil (r^2) U * dil (s^2) V = dil (s^2) U * dil (r^2) V := by
      have he := congrArg (reflect (d+d)) e
      dsimp only [R] at he
      simp only [← reflect_mul _ _ (hdeg r hr _ hu) (hdeg s (hr.trans hrs) _ hv),
        ← reflect_mul _ _ (hdeg s (hr.trans hrs) _ hu) (hdeg r hr _ hv), reflect_reflect] at he
      exact he
    have hu₀ : U ≠ 0 := by simpa [U] using hp₀
    have hv₀ : V ≠ 0 := by simpa [V] using hq₀
    obtain ⟨u, hu'⟩ := proportional_of_cross (sq_pos_of_pos hr) (by nlinarith : r^2 < s^2)
      hu₀ hv₀ ex
    have heq : P = C (conj u) * Q := by
      have hh := congrArg (map (starRingEnd ℂ)) hu'
      simpa [U, V, Polynomial.map_map] using hh
    obtain ⟨z, hz, hn⟩ : ∃ z ∈ A, Q.eval z ≠ 0 := by by_contra! h; exact hq₀ (detect Q hq h)
    refine ⟨conj u, ?_, heq⟩
    have h := h₁ z hz; rw [heq, eval_mul, eval_C, norm_mul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (h.trans (one_mul _).symm)
  · rintro ⟨c, hc, rfl⟩; simp [hc]

/-- **Magnitude ambiguity at twice the polynomial degree.** For every positive integer $d$ there
are two complex polynomials $P,Q$ of degree $d$ that are not scalar multiples of one another
yet, for every $r>0$, there are $2d$ distinct points on $|z|=r$ where $|P(z)|=|Q(z)|$.

Source: proved here. -/
theorem exists_nonproportional_eq_norm_on_circles (d : ℕ) (hd : 0 < d) :
    ∃ P Q : ℂ[X], P.natDegree = d ∧ Q.natDegree = d ∧ (¬ ∃ c : ℂ, P = C c * Q) ∧
      ∀ r : ℝ, 0 < r → ∃ S : Finset ℂ, S.card = 2 * d ∧
        ∀ z ∈ S, ‖z‖ = r ∧ ‖P.eval z‖ = ‖Q.eval z‖ := by
  classical
  refine ⟨X ^ d + C I, X ^ d - C I, natDegree_X_pow_add_C, natDegree_X_pow_sub_C _, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h₁ := congrArg (fun f : ℂ[X] => f.coeff d) hc
    have h₀ := congrArg (fun f : ℂ[X] => f.eval 0) hc
    simp [coeff_C, hd.ne'] at h₁
    subst c
    have hi : I = -I := by simpa [hd.ne'] using h₀
    have := congrArg im hi; norm_num at this
  · intro r hr
    have hn : 0 < 2 * d := by omega
    let S := nthRootsFinset (2 * d) (1 : ℂ)
    refine ⟨S.image (fun z => (r : ℂ) * z), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (ofReal_ne_zero.mpr hr.ne'))]
      exact (isPrimitiveRoot_exp _ hn.ne').card_nthRootsFinset
    · intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      have hu' := (mem_nthRootsFinset hn _).mp hu
      refine ⟨by simp [norm_eq_one_of_pow_eq_one hu' hn.ne', abs_of_pos hr], ?_⟩
      have hu₂ : (u ^ d) ^ 2 = 1 ^ 2 := by rw [← pow_mul, Nat.mul_comm, hu', one_pow]
      have hreal : conj (((r : ℂ) * u) ^ d) = ((r : ℂ) * u) ^ d := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu₂ with h | h <;> simp [mul_pow, h]
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C]
      rw [← norm_conj (((r : ℂ) * u) ^ d + I), map_add, hreal, conj_I, sub_eq_add_neg]

end Polynomial
