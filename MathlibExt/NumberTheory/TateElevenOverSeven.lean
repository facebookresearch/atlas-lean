/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Polynomial
private abbrev tate {F : Type*} [Field F] (b c : F) : WeierstrassCurve F := ⟨1 - c, -b, -b, 0, 0⟩
private def F₁₁ {F : Type*} [Field F] (b c : F) :=
  (c ^ 3 - b * (b - c)) * (b - c) ^ 3 - c * b * (b - c - c ^ 2) ^ 3
private lemma eqn {F : Type*} [Field F] (b c : F) : (tate b c).toAffine.Equation 0 0 := by
  simp [Affine.equation_iff, tate]
private lemma elevenPoly {F : Type*} [Field F] (b c : F) :
    ((tate b c).preΨ' 11).eval 0 = b ^ 40 * F₁₁ b c := by
  let W := tate b c
  have c3 : W.Ψ₃.eval 0 = -b ^ 3 := by simp [W, tate, Ψ₃, b₈]; ring
  have c4 : W.preΨ₄.eval 0 = -c * b ^ 4 := by simp [W, tate, preΨ₄, b₈, b₄, b₆]; ring
  have sq : W.Ψ₂Sq.eval 0 = b ^ 2 := by simp [W, tate, Ψ₂Sq, b₆]
  have r5 := congrArg (eval 0) (W.preΨ'_odd 0)
  have r6 := congrArg (eval 0) (W.preΨ'_even 0)
  have r7 := congrArg (eval 0) (W.preΨ'_odd 1)
  have r11 := congrArg (eval 0) (W.preΨ'_odd 3)
  norm_num [preΨ'_one, preΨ'_two, preΨ'_three, preΨ'_four, eval_sub, eval_mul, eval_pow,
      c3, c4, sq] at r5 r6 r7 r11
  change (W.preΨ' 11).eval 0 = _; rw [r11, r7, r6, r5]; unfold F₁₁; ring
private lemma orderAt {F : Type*} [Field F] [DecidableEq F] (b c : F) [(tate b
    c).IsElliptic] (hb : b ≠ 0) :
    addOrderOf (Affine.Point.mk (eqn b c)) = 11 ↔ F₁₁ b c = 0 := by
  classical
  let W := tate b c; let h := Affine.equation_iff_nonsingular.mp (eqn b c)
  let P : W.toAffine.Point := .some 0 0 h
  have non : P ≠ 0 := Affine.Point.some_ne_zero _
  have sq := evalEval_ψ_sq W (eqn b c) 11
  rw [show (11 : ℤ) = (11 : ℕ) by rfl, ΨSq_ofNat, ite_eq_right (by decide : ¬Even (11 :
      ℕ)), mul_one, eval_pow, elevenPoly] at sq
  change ((tate b c).ψ (11 : ℤ)).evalEval 0 0 ^ 2 = (b ^ 40 * F₁₁ b c) ^ 2 at sq
  have iff : (11 : ℤ) • P = 0 ↔ F₁₁ b c = 0 := by
    rw [Affine.Point.smul_some_eq_zero_iff]; constructor
    · intro he; rw [he, zero_pow (by decide), eq_comm, pow_eq_zero_iff (by decide)] at sq
      exact (mul_eq_zero.mp sq).resolve_left (pow_ne_zero _ hb)
    · intro he; rw [he, mul_zero, zero_pow (by decide), pow_eq_zero_iff (by decide)] at sq; exact sq
  change addOrderOf P = 11 ↔ _
  rw [← iff]; change addOrderOf P = 11 ↔ (11 : ℕ) • P = 0; rw
      [←addOrderOf_dvd_iff_nsmul_eq_zero, Nat.dvd_prime (by decide : Nat.Prime 11),
      or_iff_right (fun h => non (by have z := addOrderOf_nsmul_eq_zero P; simp [h] at z))]
private def pars : List (ZMod 7 × ZMod 7) := [(1, 4), (2, 3), (4, 1), (4, 3), (5, 1)]
private instance sev : Fact (Nat.Prime 7) := ⟨by decide⟩
private def disc {F : Type*} [Field F] (b c : F) := (tate b c).Δ
private lemma finiteData (b c : ZMod 7) : (disc b c ≠ 0 ∧ b ≠ 0 ∧ F₁₁ b c = 0) ↔ (b, c) ∈ pars := by
  exact (by decide +kernel : ∀ x y : ZMod 7, (disc x y ≠ 0 ∧ x ≠ 0 ∧ F₁₁ x y = 0) ↔ (x, y)
      ∈ pars) b c
private lemma chart {F : Type*} [Field F] (r s : F) (hs : s ≠ 0) (hr1 : r ≠ 1) :
    F₁₁ (r * s * (r - 1)) (s * (r - 1)) = 0 ↔ r * (s - 1) ^ 3 = (r - 1) * (r - s) := by
  have e : F₁₁ (r * s * (r - 1)) (s * (r - 1)) =
      (s * (r - 1)) ^ 5 * (r - 1) ^ 3 * (r * (s - 1) ^ 3 - (r - 1) * (r - s)) := by
    unfold F₁₁; ring
  rw [e, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hs
      (sub_ne_zero.mpr hr1))) (pow_ne_zero _ (sub_ne_zero.mpr hr1))), sub_eq_zero]
private lemma sevenSize {b c : ZMod 7} [(tate b c).IsElliptic] (h : (b, c) ∈ pars) :
    Nat.card (tate b c).toAffine.Point = 11 ∧ (tate b c).j = 1 := by
  classical
  have g := (finiteData b c).mpr h
  have o := (orderAt b c g.2.1).mpr g.2.2
  have dv := addOrderOf_dvd_natCard (Affine.Point.mk (eqn b c)); rw [o] at dv
  have bound := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound (tate b c)
  rw [Nat.card_zmod] at bound
  have pos : 0 < Nat.card (tate b c).toAffine.Point := Nat.card_pos
  obtain ⟨k, hk⟩ := dv
  have up : Nat.card (tate b c).toAffine.Point < 22 := by
    by_contra! h
    have hn : (22 : ℤ) ≤ Nat.card (tate b c).toAffine.Point := by exact_mod_cast h
    norm_num at bound; nlinarith [sq_nonneg ((Nat.card (tate b c).toAffine.Point : ℤ) - 22)]
  refine ⟨by omega, ?_⟩
  rw [WeierstrassCurve.j_eq, mul_comm, ←div_eq_mul_inv]; exact (by decide +kernel : ∀ x y
      : ZMod 7, (x, y) ∈ pars → (tate x y).c₄ ^ 3 / (tate x y).Δ = 1) b c h

private def xy {F : Type*} [Field F] {W : WeierstrassCurve F} : W.toAffine.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)
private def op {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) :
    Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (x, y), some (z, w) => if x = z ∧ y = W.toAffine.negY z w then none else
    let m := W.toAffine.slope x z y w
    some (W.toAffine.addX x z m, W.toAffine.addY x z y m)
private lemma xyAdd {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    (P Q : W.toAffine.Point) : xy (P + Q) = op W (xy P) (xy Q) := by
  cases P with
  | zero => change xy (0 + Q) = _; rw [zero_add]; rfl
  | some x y h => cases Q with
    | zero => change xy ((Affine.Point.some x y h) + 0) = _; rw [add_zero]; rfl
    | some z w h' =>
      by_cases e : x = z ∧ y = W.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq e.1 e.2]; simp only [xy, op, ite_eq_left e]
      · rw [Affine.Point.add_some e]; simp only [xy, op, ite_eq_right e]
private def multiple {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (P : Option (F × F)) : ℕ → Option (F × F)
  | 0 => none
  | n + 1 => op W (multiple W P n) P
private lemma xyMul {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    (P : W.toAffine.Point) (n : ℕ) : xy (n • P) = multiple W (xy P) n := by
  induction n with
  | zero => simp [multiple, xy]
  | succ n h => rw [succ_nsmul, xyAdd, h]; rfl
private lemma beforeSeven (p : ℕ) [Fact p.Prime] (h : p < 7) (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] (P : W.toAffine.Point) : addOrderOf P ≠ 11 := by
  intro hp
  have b := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound W
  rw [Nat.card_zmod] at b
  have n : addOrderOf P ≤ Nat.card W.toAffine.Point := addOrderOf_le_card
  rw [hp] at n
  have pp : p ≤ 5 := by
    have prime := Fact.out (p := Nat.Prime p); by_contra! e
    have he : p = 6 := by omega
    exact (by decide : ¬Nat.Prime 6) (he ▸ prime)
  have hn : (11 : ℤ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast n
  have pr : (p : ℤ) ≤ 5 := by exact_mod_cast pp
  have dif : (p : ℤ) + 1 - Nat.card W.toAffine.Point ≤ -5 := by omega
  nlinarith [sq_nonneg ((p : ℤ) + 1 - Nat.card W.toAffine.Point + 5)]

/-- **Tate normal forms with a point of order eleven over $\mathbb F_7$.**
For $y^2+(1-c)xy-by=x^3-bx^2$, put $b=rs(r-1)$ and $c=s(r-1)$.
Assume the curve is smooth, $rs\ne0$ and $r\ne1$. Its point $(0,0)$ has order eleven exactly
when $r(s-1)^3=(r-1)(r-s)$. No smaller prime field admits a point of order eleven on a smooth
elliptic curve. Over the field of seven elements the complete list of parameter pairs is
$(1,4),(2,3),(4,1),(4,3),(5,1)$. Each curve has invariant one and is generated by $(0,0)$.
For $(1,4)$ its first five multiples are $(0,0),(1,4),(4,4),(2,5),(3,6)$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 5, Problem 3(h), p. 7,
<https://math.mit.edu/classes/18.783/2021/ProblemSet5.pdf#page=7>. The least prime, census
and multiples are derived here. -/
public theorem tate_normal_forms_order_eleven_over_seven :
    letI publicSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
    let E (F : Type) [Field F] (b c : F) : WeierstrassCurve F := ⟨1 - c, -b, -b, 0, 0⟩
    (∀ (F : Type) [Field F] [DecidableEq F] (r s : F), r ≠ 0 → s ≠ 0 → r ≠ 1 →
      let W := E F (r * s * (r - 1)) (s * (r - 1))
      ∀ (_ : W.IsElliptic), ∃ h : W.toAffine.Nonsingular 0 0,
        addOrderOf (Affine.Point.some 0 0 h) = 11 ↔ r * (s - 1) ^ 3 = (r - 1) * (r - s)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p < 7 → ∀ (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
      (P : W.toAffine.Point), addOrderOf P ≠ 11) ∧
    (∀ b c : ZMod 7, (∃ h : (E (ZMod 7) b c).toAffine.Nonsingular 0 0,
      (E (ZMod 7) b c).IsElliptic ∧ addOrderOf (Affine.Point.some 0 0 h) = 11) ↔
        (b, c) ∈ ([(1, 4), (2, 3), (4, 1), (4, 3), (5, 1)] : List (ZMod 7 × ZMod 7))) ∧
    (∀ b c : ZMod 7, (b, c) ∈ ([(1, 4), (2, 3), (4, 1), (4, 3), (5, 1)] : List (ZMod 7 × ZMod 7)) →
      ∃ (_el : (E (ZMod 7) b c).IsElliptic), Nat.card (E (ZMod 7) b c).toAffine.Point = 11 ∧
        (E (ZMod 7) b c).j = 1 ∧ ∀ Q : (E (ZMod 7) b c).toAffine.Point,
          ∃ n : ℕ, ∃ h : (E (ZMod 7) b c).toAffine.Nonsingular 0 0, n • Affine.Point.some 0
              0 h = Q) ∧
    ∃ h : (E (ZMod 7) 1 4).toAffine.Nonsingular 0 0,
      ∀ n : Fin 5, let v := (![(0, 0), (1, 4), (4, 4), (2, 5), (3, 6)] : Fin 5 → ZMod 7 × ZMod 7) n
        ∃ h' : (E (ZMod 7) 1 4).toAffine.Nonsingular v.1 v.2,
          (n.val + 1) • Affine.Point.some 0 0 h = Affine.Point.some v.1 v.2 h' := by
  dsimp only
  refine ⟨?_, beforeSeven, ?_, ?_, ?_⟩
  · intro F f d r s hr hs hr1 el
    have hb := mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1)
    change (tate (r * s * (r - 1)) (s * (r - 1))).IsElliptic at el
    let c := s * (r - 1); let b := r * s * (r - 1)
    exact ⟨Affine.equation_iff_nonsingular.mp (eqn b c), (orderAt b c hb).trans (chart r s hs hr1)⟩
  · intro b c; change _ ↔ (b, c) ∈ pars; rw [←finiteData]; constructor
    · rintro ⟨h, el, o⟩
      change (tate b c).IsElliptic at el
      have d : disc b c ≠ 0 := isUnit_iff_ne_zero.mp el.isUnit
      have bn : b ≠ 0 := by
        intro hi; subst b; apply d
        simp [disc, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
      exact ⟨d, bn, (orderAt b c bn).mp o⟩
    · rintro ⟨d, bn, v⟩; have el : (tate b c).IsElliptic := ⟨isUnit_iff_ne_zero.mpr d⟩
      exact ⟨Affine.equation_iff_nonsingular.mp (eqn b c), el, (orderAt b c bn).mpr v⟩
  · intro b c h; have data := (finiteData b c).mpr h
    have el : (tate b c).IsElliptic := ⟨isUnit_iff_ne_zero.mpr data.1⟩
    obtain ⟨size, j⟩ := sevenSize h; refine ⟨el, size, j, ?_⟩
    intro Q; have primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
    obtain ⟨n, hn⟩ := mem_multiples_of_prime_card size (Affine.Point.some_ne_zero
        (Affine.equation_iff_nonsingular.mp (eqn b c))) (g' := Q)
    exact ⟨n, _, hn⟩
  · have el : (tate (1 : ZMod 7) 4).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩
    let h := Affine.equation_iff_nonsingular.mp (eqn (1 : ZMod 7) 4)
    refine ⟨h, fun n => ?_⟩
    let v := (![(0, 0), (1, 4), (4, 4), (2, 5), (3, 6)] : Fin 5 → ZMod 7 × ZMod 7) n
    let P : (tate (1 : ZMod 7) 4).toAffine.Point := Affine.Point.some 0 0 h
    have ev : xy ((n.val + 1) • P) = some v := (xyMul P _).trans ((by decide +kernel : ∀ n : Fin 5,
      multiple (tate (1 : ZMod 7) 4) (some (0, 0)) (n.val + 1) = some (( ![(0, 0), (1, 4),
          (4, 4), (2, 5), (3, 6)] : Fin 5 → ZMod 7 × ZMod 7) n)) n)
    change ∃ h', (n.val + 1) • P = Affine.Point.some v.1 v.2 h'
    cases eq : (n.val + 1) • P with
    | zero => rw [eq] at ev; contradiction
    | some x y hxy =>
      rw [eq] at ev; obtain e := Option.some.inj ev
      obtain ⟨ex, ey⟩ := Prod.mk.inj (e.trans (Prod.mk.eta (p := v)).symm)
      subst x; subst y; exact ⟨hxy, rfl⟩
end MetaMathlibExt
