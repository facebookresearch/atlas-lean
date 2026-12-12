/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TwoReactionStaticACR
import Mathlib.Tactic.Linarith

/-! # Invariant concentration lines and transverse drift

The source segment being axis-parallel is not sufficient: the two reaction
vectors must also have opposite nonzero components normal to the line.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 4.1, Eqs. (4.1)–(4.3).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.TwoReactionACR

/-- The positive line has zero normal component of the mass-action field.
The condition states tangency, hence invariance on the positive solution domain.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 4.1(1), Eq. (4.1). -/
def TangentLine (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  0 < a ∧ ∀ x, Positive x → coordinate i x = a → coordinate i (field r s k l x) = 0

private theorem normal_field (r s : Reaction) (k l : ℝ) (i : Species) (x : State) :
    coordinate i (field r s k l x) =
      (k * monomial r.src x) * coordinate i (vector r) +
        (l * monomial s.src x) * coordinate i (vector s) := by
  cases i <;> rfl

/-- For opposite normal reaction components the positive normal-zero locus
is its own scalar binomial. The vectors need not be oppositely proportional
in the other component, so this locus need not consist of equilibria.

Derived here by cancelling the common positive second monomial.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (4.1), Theorem 4.1(1). -/
theorem normal_zero_iff {r s : Reaction} {k l : ℝ} (hk : 0 < k) (i : Species)
    (hr : coordinate i (vector r) ≠ 0) {x : State} (hx : Positive x) :
    coordinate i (field r s k l x) = 0 ↔ monomial (difference r s) x =
      -(l * coordinate i (vector s)) / (k * coordinate i (vector r)) := by
  have hm : monomial s.src x ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _)).ne'
  rw [normal_field, monomial_difference r s x hx, div_eq_div_iff hm (mul_ne_zero hk.ne' hr)]
  constructor <;> intro h <;> linarith only [show _ from h]

private def atLine (i : Species) (a b : ℝ) : State :=
  match i with
  | .X => (a, b)
  | .Y => (b, a)

private theorem positive_atLine (i : Species) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Positive (atLine i a b) := by cases i <;> exact ⟨‹_›, ‹_›⟩

private theorem coordinate_atLine (i : Species) (a b : ℝ) :
    coordinate i (atLine i a b) = a := by cases i <;> rfl

private theorem monomial_atLine (i : Species) (c : State) (a b : ℝ) :
    monomial c (atLine i a b) = a ^ coordinate i c * b ^ coordinate (other i) c := by
  cases i
  · rfl
  · exact mul_comm _ _

/-- The exact invariant-line classification, including uniqueness of the
positive line. If both normal directions vanish, every positive line is
tangent, not a unique line. If the directions point the same way there is
no such line even when the two sources share the other coordinate.

Derived here by testing at two positive values of the other species and
using the normal binomial equation. This supplies the condition omitted in
Summary Theorem 5.1(1).

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 4.1(1). -/
theorem unique_tangentLine_iff {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (i : Species) : (∃! a, TangentLine r s k l i a) ↔
      coordinate i (difference r s) ≠ 0 ∧ coordinate (other i) (difference r s) = 0 ∧
      coordinate i (vector r) * coordinate i (vector s) < 0 := by
  let u := coordinate i (vector r)
  let v := coordinate i (vector s)
  let c := difference r s
  constructor
  · rintro ⟨a, ⟨ha, ht⟩, hu⟩
    let x := atLine i a 1
    have hx := positive_atLine i ha one_pos
    have hz := ht x hx (coordinate_atLine i a 1)
    rw [normal_field] at hz
    change (k * monomial r.src x) * u + (l * monomial s.src x) * v = 0 at hz
    have hm (c' : State) : 0 < monomial c' x :=
      mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _)
    have hp := mul_pos hk (hm r.src)
    have hq := mul_pos hl (hm s.src)
    have hune : u ≠ 0 := by
      intro h₁
      have hre : v = 0 := by
        rw [h₁, mul_zero, zero_add] at hz
        exact (mul_eq_zero.mp hz).resolve_left hq.ne'
      have hall (z : ℝ) (hz : 0 < z) : TangentLine r s k l i z := by
        refine ⟨hz, fun x _ _ => ?_⟩
        rw [normal_field]
        change _ * u + _ * v = _
        simp [h₁, hre]
      have a1 := hu 1 (hall 1 one_pos)
      have a2 := hu 2 (hall 2 (by norm_num))
      exact (by norm_num : (1 : ℝ) ≠ 2) (a1.trans a2.symm)
    have hsign : u * v < 0 := by
      have he : v = -(k * monomial r.src x) * u / (l * monomial s.src x) := by
        apply (eq_div_iff hq.ne').2
        nlinarith only [hz]
      rw [he, ← mul_div_assoc, show u * (-(k * monomial r.src x) * u) =
        -(k * monomial r.src x) * u ^ 2 by ring]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp)
        (sq_pos_of_ne_zero hune)) hq
    let R := -(l * v) / (k * u)
    have he (b : ℝ) (hb : 0 < b) : a ^ coordinate i c * b ^ coordinate (other i) c = R := by
      rw [← monomial_atLine]
      exact (normal_zero_iff hk i hune (positive_atLine i ha hb)).mp
        (ht _ (positive_atLine i ha hb) (coordinate_atLine i a b))
    have h₁ := he 1 one_pos
    rw [Real.one_rpow, mul_one] at h₁
    -- Compare the evaluations at other concentration 1 and 2.
    have h₂' : (2 : ℝ) ^ coordinate (other i) c = 1 := by
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos ha (coordinate i c)).ne'
      calc _ = R := he 2 (by norm_num)
           _ = a ^ coordinate i c * 1 := by rw [← h₁, mul_one]
    have ho : coordinate (other i) c = 0 :=
      (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp
        (h₂'.trans (Real.rpow_zero 2).symm)
    refine ⟨?_, ho, hsign⟩
    intro hi
    have hi' : coordinate i c = 0 := hi
    have hR : R = 1 := by simpa only [hi', Real.rpow_zero] using h₁.symm
    have hc : c = (0, 0) := by
      cases i <;> exact Prod.ext (by assumption) (by assumption)
    have hall (z : ℝ) (hz : 0 < z) : TangentLine r s k l i z := by
      refine ⟨hz, fun x hx _ => (normal_zero_iff hk i hune hx).2 ?_⟩
      change monomial c x = R
      simp [hc, hR, monomial]
    exact (by norm_num : (1 : ℝ) ≠ 2) ((hu 1 (hall 1 one_pos)).trans
      (hu 2 (hall 2 (by norm_num))).symm)
  · rintro ⟨hi, ho, hsign⟩
    have hune : u ≠ 0 := by
      intro hz
      change u * v < 0 at hsign
      rw [hz, zero_mul] at hsign
      exact (lt_irrefl _) hsign
    let R := -(l * v) / (k * u)
    have hR : 0 < R := by
      apply pos_of_mul_pos_left (b := (k * u) ^ 2)
      · change 0 < (-(l * v) / (k * u)) * (k * u) ^ 2
        field_simp [hk.ne', hune]
        have hp : 0 < (l * k) * -(u * v) := mul_pos (mul_pos hl hk) (neg_pos.mpr hsign)
        nlinarith only [hp]
      · positivity
    let a := R ^ (coordinate i c)⁻¹
    have ha : 0 < a := Real.rpow_pos_of_pos hR _
    have hline (z : ℝ) : TangentLine r s k l i z ↔ 0 < z ∧ z = a := by
      constructor
      · rintro ⟨hz, h⟩
        let x := atLine i z 1
        have hx := positive_atLine i hz one_pos
        have hm := (normal_zero_iff hk i hune hx).mp (h x hx (coordinate_atLine i z 1))
        exact ⟨hz, (coordinate_atLine i z 1).symm.trans
          ((binomial_eq_coordinate hx hR i hi ho).mp hm)⟩
      · rintro ⟨hz, rfl⟩
        refine ⟨hz, fun x hx he => (normal_zero_iff hk i hune hx).mpr ?_⟩
        exact (binomial_eq_coordinate hx hR i hi ho).mpr he
    exact ⟨a, (hline a).mpr ⟨ha, rfl⟩, fun z hz => ((hline z).mp hz).2⟩

/-- The slope of a reaction vector when written with the selected species on
its horizontal axis. Use it only with nonzero normal reaction component.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Section 4, Eq. (4.3). -/
noncomputable def slope (i : Species) (r : Reaction) : ℝ :=
  coordinate (other i) (vector r) / coordinate i (vector r)

/-- The ordered summand in the source's slope test, using the totalized-zero
convention for the zero source-difference terms. In the invariant-line
regime the remaining denominator is nonzero.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 5.1(c–e). -/
noncomputable def slopeTerm (i : Species) (r s : Reaction) : ℝ :=
  -coordinate i (difference r s) * slope i r -
    coordinate (other i) (difference r s) * slope (other i) r

/-- In the rescaled field the transverse drift equals the weighted first
normal component times `σ₁−σ₂`. The printed Eq. (4.3) has the opposite
sign in this term. In the invariant-line setting the rescaled second flux
`F` is `k₂ x^(a₂−a₁)`, but the identity does not require this substitution.

Derived here by expanding the two coordinates and eliminating the second flux.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (4.2)–(4.3), corrected. -/
theorem transverse_drift {r s : Reaction} (i : Species) (k F : ℝ)
    (hr : coordinate i (vector r) ≠ 0) (hs : coordinate i (vector s) ≠ 0) :
    (k * coordinate (other i) (vector r) + F * coordinate (other i) (vector s)) -
      slope i s * (k * coordinate i (vector r) + F * coordinate i (vector s)) =
      k * coordinate i (vector r) * (slope i r - slope i s) := by
  unfold slope
  field_simp [hr, hs]
  ring

end Domains.Biology.Dynamics.TwoReactionACR
