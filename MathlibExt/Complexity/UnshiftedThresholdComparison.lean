/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real

/-- **An interval-mass bound removes the shift in a polynomial threshold comparison.**
Let $F,G:\mathbb R\to\mathbb R$ be arbitrary functions, $k$ a positive integer, and
$A\ge0$, $D\ge0$ real numbers. Suppose that for every real $u$ and every $h>0$,
$G(u-h)-D/h^4\le F(u)\le G(u+h)+D/h^4$ and $G(u+h)-G(u)\le A h^{1/k}$. Then
$|F(u)-G(u)|\le(A+1)D^{1/(4k+1)}$ for every real $u$.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (Theorem 11.71, p. 364, and the
preceding Carbery–Wright estimate, p. 363)][odonnell2021boolean]. The book removes the shift
for distributions of polynomial threshold functions, with an asymptotic error estimate; this
abstract lemma, with its explicit coefficient and the case $D=0$, is proved here. -/
theorem unshifted_threshold_comparison (F G : ℝ → ℝ) (k : ℕ) (hk : 0 < k) (A D : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (shift : ∀ u h : ℝ, 0 < h → G (u-h)-D/h^4 ≤ F u ∧ F u ≤ G (u+h)+D/h^4)
    (interval : ∀ u h : ℝ, 0 < h → G (u+h)-G u ≤ A*h^((k:ℝ)⁻¹)) :
    ∀ u, |F u-G u| ≤ (A+1)*D^((4*(k:ℝ)+1)⁻¹) := by
  intro u
  have bound (t : ℝ) (hp : 0<t) (hz : D ≤ t^(4*k+1)) : |F u-G u| ≤ (A+1)*t := by
    let h := t^k; have pos : 0<h := pow_pos hp _
    have m := shift u h pos; have right := interval u h pos; have left := interval (u-h) h pos
    rw [sub_add_cancel] at left
    have root : h^((k:ℝ)⁻¹)=t := by dsimp [h]; exact Real.pow_rpow_inv_natCast hp.le hk.ne'
    have budget : D/h^4 ≤ t := by
      apply (div_le_iff₀ (pow_pos pos 4)).mpr; exact hz.trans_eq (by dsimp [h]; ring)
    rw [root] at right left; rw [abs_le]; constructor <;> linarith [m.1,m.2]
  by_cases z : D=0
  · subst D; have ap : 0<A+1 := by linarith
    have q : (4*(k:ℝ)+1)⁻¹ ≠ 0 := by positivity
    rw [zero_rpow q,mul_zero]; apply le_of_forall_pos_le_add; intro e ep
    have h := bound (e/(A+1)) (div_pos ep ap) (by positivity)
    simpa [show (A+1)*(e/(A+1))=e by field_simp] using h
  · have dpos : 0<D := lt_of_le_of_ne hD (Ne.symm z)
    apply bound _ (rpow_pos_of_pos dpos _); apply le_of_eq; symm
    rw [← rpow_natCast, ← rpow_mul hD]; push_cast; rw [inv_mul_cancel₀ (by positivity),rpow_one]

end MathlibExt.Complexity
