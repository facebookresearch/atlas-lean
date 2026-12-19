/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shrinking a polynomial's zero strip by symmetric imaginary shifts -/

public noncomputable section
namespace Polynomial
open ComplexConjugate

/-- **The average of two opposite imaginary shifts.** For a real polynomial $p$ and a real
step $h$, this is the complex polynomial $(p(X+ih)+p(X-ih))/2$.

Source: O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite–Poulain theorems for linear finite
difference operators*, Constr. Approx. 52 (2020), 357–393,
[DOI](https://doi.org/10.1007/s00365-020-09507-0), read in
[arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1), §1, (1.3), p. 2, specialized to
the two shifts with equal weights $1/2$. The same formula defines the zero step here. -/
@[expose] def imaginaryShiftAverage (p : ℝ[X]) (h : ℝ) : ℂ[X] :=
  let P := p.map (algebraMap ℝ ℂ)
  C (1 / 2 : ℂ) * (P.comp (X + C (h * Complex.I)) + P.comp (X - C (h * Complex.I)))

namespace ShiftStrip
private lemma average_eval (p : ℝ[X]) (h : ℝ) (z : ℂ) :
    (p.imaginaryShiftAverage h).eval z =
      (aeval (z + h * Complex.I) p + aeval (z - h * Complex.I) p) / 2 := by
  simp [imaginaryShiftAverage, eval_comp]; ring

-- Multiplying the squared distances to a root and its conjugate removes their imaginary
-- cross term. The resulting comparison works even if the smaller product is zero.
private lemma pair_strict (z w : ℂ) (h Δ : ℝ) (side : 0 < z.im * h) (hΔ : 0 ≤ Δ)
    (hw : |w.im| ≤ Δ) (gap : Δ ^ 2 < z.im ^ 2 + h ^ 2) :
    ‖z - h * Complex.I - w‖ * ‖z - h * Complex.I - conj w‖ <
      ‖z + h * Complex.I - w‖ * ‖z + h * Complex.I - conj w‖ := by
  have id : (‖z + h * Complex.I - w‖ * ‖z + h * Complex.I - conj w‖) ^ 2 -
      (‖z - h * Complex.I - w‖ * ‖z - h * Complex.I - conj w‖) ^ 2 =
      8 * (z.im * h) * ((z.re - w.re) ^ 2 + z.im ^ 2 + h ^ 2 - w.im ^ 2) := by
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have le : w.im ^ 2 ≤ Δ ^ 2 := by simpa using (sq_le_sq₀ (abs_nonneg _) hΔ).mpr hw
  have pos : 0 < 8 * (z.im * h) * ((z.re - w.re) ^ 2 + z.im ^ 2 + h ^ 2 - w.im ^ 2) :=
    mul_pos (mul_pos (by norm_num) side) (by linarith [sq_nonneg (z.re - w.re)])
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp; linarith

private lemma strict_prod (s : Multiset ℂ) (f g : ℂ → ℝ) (ne : s ≠ 0)
    (fg : ∀ w ∈ s, 0 ≤ f w ∧ f w < g w) : (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (ne rfl).elim
  | cons w s ih =>
    have hw := fg w (Multiset.mem_cons_self ..)
    by_cases h : s = 0
    · simpa [h] using hw.2
    · have tail := ih h (fun r hr ↦ fg r (Multiset.mem_cons_of_mem hr))
      have nn : 0 ≤ (s.map f).prod := Multiset.prod_nonneg (by
        intro t ht; obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
        exact (fg _ (Multiset.mem_cons_of_mem hr)).1)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (mul_le_mul_of_nonneg_right hw.2.le nn).trans_lt
        (mul_lt_mul_of_pos_left tail (hw.1.trans_lt hw.2))

private lemma shift_strict (p : ℝ[X]) (hp : 0 < p.natDegree) (z : ℂ) (h Δ : ℝ)
    (side : 0 < z.im * h) (hΔ : 0 ≤ Δ) (strip : ∀ w ∈ p.aroots ℂ, |w.im| ≤ Δ)
    (gap : Δ ^ 2 < z.im ^ 2 + h ^ 2) :
    ‖aeval (z - h * Complex.I) p‖ < ‖aeval (z + h * Complex.I) p‖ := by
  let P := p.map (algebraMap ℝ ℂ)
  let s := P.roots
  have pn : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr
    (ne_zero_of_natDegree_gt hp)
  have sc : s.card = p.natDegree := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective _
  have conjP : P.map (starRingEnd ℂ) = P := by
    ext j; simp only [P, coeff_map]; exact Complex.conj_ofReal _
  have conjS : s.map conj = s := by
    have eq := (IsAlgClosed.splits P).roots_map_of_injective (starRingEnd ℂ).injective
    rw [conjP] at eq; exact eq.symm
  let d (v w : ℂ) := ‖v - w‖
  have prod (v : ℂ) : ‖aeval v p‖ = ‖P.leadingCoeff‖ * (s.map (d v)).prod := by
    rw [← eval_map_algebraMap, (IsAlgClosed.splits P).eval_eq_prod_roots v, norm_mul]
    congr 1; exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)
  have pair (v : ℂ) : (s.map (fun w ↦ d v w * d v (conj w))).prod = (s.map (d v)).prod ^ 2 := by
    rw [Multiset.prod_map_mul]; have e : (s.map fun w ↦ d v (conj w)) = s.map (d v) := by
      change s.map (d v ∘ conj) = _; rw [← Multiset.map_map, conjS]
    rw [e, pow_two]
  let m := z - h * Complex.I; let a := z + h * Complex.I
  have ineq := strict_prod s (fun w ↦ d m w * d m (conj w)) (fun w ↦ d a w * d a (conj w))
    (by intro e; rw [e] at sc; simp at sc; omega) (fun w hw ↦
      ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), pair_strict z w h Δ side hΔ (strip w hw) gap⟩)
  rw [pair, pair] at ineq
  rw [prod, prod]; apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr pn))
  exact lt_of_not_ge fun ge ↦ (not_le_of_gt ineq) (by
    change (s.map (d a)).prod ≤ (s.map (d m)).prod at ge
    have nn (v) : 0 ≤ (s.map (d v)).prod := Multiset.prod_nonneg (by simp [d])
    exact (sq_le_sq₀ (nn _) (nn _)).mpr ge)

end ShiftStrip

open ShiftStrip in
/-- **Strip contraction for symmetric imaginary shifts.** If every complex zero of a nonconstant
real polynomial $p$ satisfies $|\Im z|\le\Delta$, with $\Delta\ge0$, then every zero of
$(p(X+ih)+p(X-ih))/2$ satisfies $|\Im z|\le\sqrt{\max(\Delta^2-h^2,0)}$. In particular,
all the shifted average's zeros are real when $|h|\ge\Delta$. Repeated roots are allowed.

Source: O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite–Poulain theorems for linear finite
difference operators*, Constr. Approx. 52 (2020), 357–393,
[DOI](https://doi.org/10.1007/s00365-020-09507-0), read in
[arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1), §1, paragraph following Theorem 1.10,
p. 5. They recall the strip bound for real polynomials, attributing it to de Bruijn [6,
Theorems 4 and 8] (not read). Here the extreme shift indices are $-1$ and $1$, with equal
weights. The zero step and zero input half-width are also proved here. -/
theorem imaginaryShiftAverage_strip (p : ℝ[X]) (hp : 0 < p.natDegree) (Δ h : ℝ) (hΔ : 0 ≤ Δ)
    (strip : ∀ w ∈ p.aroots ℂ, |w.im| ≤ Δ) : ∀ z ∈ (p.imaginaryShiftAverage h).roots,
      |z.im| ≤ Real.sqrt (max (Δ ^ 2 - h ^ 2) 0) := by
  intro z hz; have root := (isRoot_of_mem_roots hz).eq_zero
  rw [average_eval] at root
  by_cases zero : h = 0
  · subst h; have er : aeval z p = 0 := by simpa using root
    have mem := mem_aroots.mpr ⟨ne_zero_of_natDegree_gt hp, er⟩
    simpa [hΔ, max_eq_left (sq_nonneg Δ), Real.sqrt_sq hΔ] using strip z mem
  · by_contra! out
    have pos := Real.sqrt_nonneg (max (Δ ^ 2 - h ^ 2) 0)
    have sq := (sq_lt_sq₀ pos (abs_nonneg _)).mpr out
    rw [Real.sq_sqrt (le_max_right ..), sq_abs] at sq
    have gap : Δ ^ 2 < z.im ^ 2 + h ^ 2 := by linarith [le_max_left (Δ ^ 2 - h ^ 2) 0]
    have yn : z.im ≠ 0 := by intro e; simp [e] at out; linarith
    have equal : ‖aeval (z + h * Complex.I) p‖ = ‖aeval (z - h * Complex.I) p‖ := by
      have eq := (div_eq_zero_iff.mp root).resolve_right (by norm_num)
      exact (congrArg norm (eq_neg_of_add_eq_zero_left eq)).trans (norm_neg _)
    rcases lt_or_gt_of_ne (mul_ne_zero yn zero) with neg | pos
    · have rev := shift_strict p hp z (-h) Δ (by nlinarith) hΔ strip (by nlinarith)
      simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at rev
      linarith
    · exact (not_lt_of_ge equal.le) (shift_strict p hp z h Δ pos hΔ strip gap)

/-- **Sharpness of the imaginary-shift strip bound.** For every $\Delta\ge0$ and $h\in\mathbb R$,
$p=X^2+\Delta^2$ has its roots in $|\Im z|\le\Delta$, and the shifted average is
$X^2+\Delta^2-h^2$. Some zero of this average has imaginary part of absolute value exactly
$\sqrt{\max(\Delta^2-h^2,0)}$, including when $|h|=\Delta$ or $|h|>\Delta$.

Source: O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite–Poulain theorems for linear finite
difference operators*, Constr. Approx. 52 (2020), 357–393,
[DOI](https://doi.org/10.1007/s00365-020-09507-0), read in
[arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1), §1, paragraph following Theorem 1.10,
p. 5, for the strip bound attributed there to de Bruijn [6] (not read). Attainment by this
quadratic for every half-width and step is proved here. -/
theorem imaginaryShiftAverage_quadratic_sharp (Δ h : ℝ) (hΔ : 0 ≤ Δ) :
    let p : ℝ[X] := X ^ 2 + C (Δ ^ 2)
    (∀ w ∈ p.aroots ℂ, |w.im| ≤ Δ) ∧
      p.imaginaryShiftAverage h = X ^ 2 + C ((Δ ^ 2 - h ^ 2 : ℝ) : ℂ) ∧
      ∃ z ∈ (p.imaginaryShiftAverage h).roots, |z.im| = Real.sqrt (max (Δ ^ 2 - h ^ 2) 0) := by
  let p := (X ^ 2 + C (Δ ^ 2) : ℝ[X])
  have imag_sq (u : ℝ) : ((u : ℂ) * Complex.I) ^ 2 = -(u : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  have eq : p.imaginaryShiftAverage h = X ^ 2 + C ((Δ ^ 2 - h ^ 2 : ℝ) : ℂ) := by
    apply Polynomial.funext; intro z
    rw [ShiftStrip.average_eval]; simp [p, add_sq, sub_sq, imag_sq]; ring
  refine ⟨?_, eq, ?_⟩
  · intro w hw
    have zero := (mem_aroots.mp hw).2
    change aeval w p = 0 at zero
    have eqn : w ^ 2 + (Δ : ℂ) ^ 2 = 0 := by simpa [p] using zero
    have fac : (w - Δ * Complex.I) * (w + Δ * Complex.I) = 0 := by
      rw [mul_comm, ← sq_sub_sq, imag_sq]; simpa using eqn
    rcases mul_eq_zero.mp fac with a | a
    · rw [sub_eq_zero.mp a]; simp [abs_of_nonneg hΔ]
    · rw [eq_neg_of_add_eq_zero_left a]; simp [abs_of_nonneg hΔ]
  · let q := (X ^ 2 + C ((Δ ^ 2 - h ^ 2 : ℝ) : ℂ) : ℂ[X])
    have qn : q ≠ 0 := (monic_X_pow_add_C _ (by decide : 2 ≠ 0)).ne_zero
    change ∃ z ∈ (p.imaginaryShiftAverage h).roots, _
    rw [eq]; change ∃ z ∈ q.roots, _
    by_cases ge : 0 ≤ Δ ^ 2 - h ^ 2
    · let u := Real.sqrt (Δ ^ 2 - h ^ 2)
      refine ⟨(u : ℂ) * Complex.I, (mem_roots qn).mpr ?_, ?_⟩
      · change q.eval _ = 0; simp only [q, eval_add, eval_pow, eval_X, eval_C, imag_sq]
        have sq : (u : ℂ) ^ 2 = ((Δ ^ 2 - h ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt ge
        rw [sq, neg_add_cancel]
      · simp [max_eq_left ge, u, abs_of_nonneg (Real.sqrt_nonneg _)]
    · let u := Real.sqrt (h ^ 2 - Δ ^ 2)
      refine ⟨(u : ℂ), (mem_roots qn).mpr ?_, ?_⟩
      · change q.eval _ = 0; simp only [q, eval_add, eval_pow, eval_X, eval_C]
        exact_mod_cast (show u ^ 2 + (Δ ^ 2 - h ^ 2) = 0 by rw [Real.sq_sqrt (by linarith)]; ring)
      · simp [max_eq_right (le_of_not_ge ge)]

end Polynomial
