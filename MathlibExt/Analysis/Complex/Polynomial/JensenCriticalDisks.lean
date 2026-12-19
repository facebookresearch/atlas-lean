/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Jensen disks for nonreal critical points -/

public noncomputable section
namespace Polynomial
open Complex Finset
open scoped ComplexConjugate

-- Twice the logarithmic-derivative sum can be evaluated a conjugate pair at a time.
private lemma roots_conj_invariant (p : ℝ[X]) :
    (p.map ofRealHom).roots.map conj = (p.map ofRealHom).roots := by
  let P := p.map ofRealHom
  have h := (IsAlgClosed.splits P).roots_map_of_injective (i := conjAe.toRingHom) conjAe.injective
  have hom : conjAe.toRingHom.comp ofRealHom = ofRealHom := by ext x; simp
  change P.roots.map conjAe.toRingHom = P.roots
  rw [← h]; change ((p.map ofRealHom).map conjAe.toRingHom).roots = _
  rw [map_map, hom]

private lemma jensen_pair_neg {z r : ℂ} (hy : z.im ≠ 0) (hr : z ≠ r) (hc : z ≠ conj r)
    (hout : |r.im| < ‖z - (r.re : ℂ)‖) :
    z.im * ((1 / (z - r)).im + (1 / (z - conj r)).im) < 0 := by
  have hD := Complex.normSq_pos.mpr (sub_ne_zero.mpr hr)
  have hE := Complex.normSq_pos.mpr (sub_ne_zero.mpr hc)
  have gap : 0 < ((z.re - r.re) ^ 2 + z.im ^ 2) - r.im ^ 2 := by
    have h := (sq_lt_sq₀ (abs_nonneg r.im) (norm_nonneg _)).mpr hout
    rw [sq_abs, Complex.sq_norm, normSq_apply] at h
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h; nlinarith
  have pair : z.im * ((1 / (z - r)).im + (1 / (z - conj r)).im) =
      -(2 * z.im ^ 2 * (((z.re - r.re) ^ 2 + z.im ^ 2) - r.im ^ 2)) /
        (normSq (z - r) * normSq (z - conj r)) := by
    simp only [one_div, inv_im]; field_simp [hD.ne', hE.ne']
    simp only [normSq_apply, sub_re, conj_re, sub_im, conj_im]; ring
  rw [pair]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_ne_zero hy)) gap)) (mul_pos hD hE)

private lemma jensen_sum_occurrences {M : Type*} [AddCommMonoid M] (m : Multiset ℂ) (f : ℂ → M) :
    ∑ i : m, f i = (m.map f).sum := by
  classical
  change (univ.val.map (fun i : m ↦ f i)).sum = _
  rw [Multiset.map_univ m f]

/-- **Jensen's disk theorem.** Let $p$ be a nonconstant real polynomial. Every nonreal zero $z$
of $p'$ lies in a closed disk whose diameter joins a nonreal zero $w$ of $p$ to its complex
conjugate: $|z-\operatorname{Re}w|\le |\operatorname{Im}w|$.

Source: F. Enescu, *Polynomials: Lecture Notes, Week 9* (Fall 2010),
[§1](https://math.gsu.edu/fenescu/fall2010/lec9-polyn-2010.pdf), definition at the foot of p. 1,
Theorem 1.3 (attributed to Jensen), p. 2, and its proof on pp. 2–3. -/
theorem jensen_critical_disk (p : ℝ[X]) (hd : 0 < p.natDegree) (z : ℂ) (hz : z.im ≠ 0)
    (hc : (p.map ofRealHom).derivative.IsRoot z) :
    ∃ w ∈ (p.map ofRealHom).roots, w.im ≠ 0 ∧ ‖z - (w.re : ℂ)‖ ≤ |w.im| := by
  classical
  let P := p.map ofRealHom
  have deg : 0 < P.natDegree := by simpa [P] using hd
  have pn := ne_zero_of_natDegree_gt deg
  by_cases shared : P.eval z = 0
  · refine ⟨z, (mem_roots pn).mpr shared, hz, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), Complex.sq_norm, sq_abs, normSq_apply]
    simp [sq]
  by_contra! miss
  have flip : P.roots.map conj = P.roots := roots_conj_invariant p
  have zn (r : ℂ) (hr : r ∈ P.roots) : z ≠ r :=
    fun e ↦ shared (e ▸ (isRoot_of_mem_roots hr).eq_zero)
  let f (r : ℂ) := 1 / (z - r)
  have zero : (P.roots.map f).sum = 0 := by
    rw [← (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero shared, hc.eq_zero, zero_div]
  have flipped : (P.roots.map (fun r ↦ f (conj r))).sum = 0 := by
    change (P.roots.map (f ∘ conj)).sum = 0
    rw [← Multiset.map_map, flip, zero]
  have reindex (g : ℂ → ℂ) : (∑ i : P.roots, (g i).im) = ((P.roots.map g).sum).im := by
    rw [← jensen_sum_occurrences, Complex.im_sum]
  have terms (r : ℂ) (hr : r ∈ P.roots) : z.im * ((f r).im + (f (conj r)).im) < 0 := by
    have hr' : conj r ∈ P.roots := flip ▸ Multiset.mem_map_of_mem conj hr
    apply jensen_pair_neg hz (zn _ hr) (zn _ hr')
    by_cases h : r.im = 0
    · rw [h, abs_zero]; apply norm_pos_iff.mpr; exact sub_ne_zero.mpr fun e ↦ hz (by simp [e])
    · exact miss r hr h
  have card : 0 < Fintype.card P.roots := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]; exact deg
  have := Fintype.card_pos_iff.mp card
  have neg := sum_neg (s := (univ : Finset P.roots))
    (fun i _ ↦ terms i Multiset.coe_mem) univ_nonempty
  rw [← mul_sum, sum_add_distrib, reindex f, reindex (fun r ↦ f (conj r)), zero, flipped] at neg
  simp at neg

end Polynomial
