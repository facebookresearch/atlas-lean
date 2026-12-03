/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The average of a function that is large off a small set

Let `s` be a nonempty finite set, `t ⊆ s`, and `f` a real function with `f ≥ a` on `s \ t` (the
good points) and `f ≥ -X` on `t` (the bad points). Then the average of `f` over `s` is at least

`a (1 - #t / #s) - X #t / #s`

(`Finset.sub_mul_le_average_of_le_of_le`): `#s - #t` terms are at least `a` and `#t` terms at
least `-X`.

Gaudron and Rémond use it in the proof of Bost's inequality averaged over the torsion points:
`s` is the set of the `N^{2g}` points of `A[N]`, `t` the `t_N` of them on the theta divisor, `f(x)`
the average over the complex embeddings `σ` of the truncated logarithms `f_{X, σ}` at the
logarithms of `x`; off the divisor `f(x) ≥ a` by Bost's inequality at a point, and on it
`f(x) ≥ -X` by the truncation.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399.
-/

set_option autoImplicit false

namespace Finset

/-- **An average over good and bad points.** Let `s` be a nonempty finite set, `t ⊆ s`, and `f`
a real function with `a ≤ f x` for `x ∈ s \ t` and `-X ≤ f x` for `x ∈ t`. Then
`a (1 - #t / #s) - X #t / #s ≤ (1 / #s) ∑_{x ∈ s} f x`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399. -/
public theorem sub_mul_le_average_of_le_of_le {α : Type*} [DecidableEq α] (s t : Finset α)
    (hts : t ⊆ s) (hs : s.Nonempty) (f : α → ℝ) (a X : ℝ)
    (hgood : ∀ x ∈ s \ t, a ≤ f x) (hbad : ∀ x ∈ t, -X ≤ f x) :
    a * (1 - (t.card : ℝ) / s.card) - X * ((t.card : ℝ) / s.card) ≤
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have h1 : ((s \ t).card : ℝ) * a ≤ ∑ x ∈ s \ t, f x := by
    simpa [nsmul_eq_mul] using card_nsmul_le_sum (s \ t) f a hgood
  have h2 : (t.card : ℝ) * (-X) ≤ ∑ x ∈ t, f x := by
    simpa [nsmul_eq_mul] using card_nsmul_le_sum t f (-X) hbad
  have hc : ((s \ t).card : ℝ) + t.card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hts
  rw [← sum_sdiff hts]
  have hrw : a * (1 - (t.card : ℝ) / s.card) - X * ((t.card : ℝ) / s.card) =
      (s.card : ℝ)⁻¹ * (((s \ t).card : ℝ) * a + (t.card : ℝ) * (-X)) := by
    have hn0 : (s.card : ℝ) ≠ 0 := hn.ne'
    have hc' : ((s \ t).card : ℝ) = s.card - t.card := by linarith
    rw [hc']
    field_simp
    ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn.le)

end Finset
