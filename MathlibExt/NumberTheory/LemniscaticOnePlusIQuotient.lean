/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-!
# The one-plus-i isogeny of a lemniscatic cubic

## References

* J. S. Milne, *Elliptic Curves*, second edition, III, Example 3.18(a).
-/
open Complex WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
namespace WeierstrassCurve
private abbrev E (a : ℂ) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, a, 0⟩

private lemma disc {a : ℂ} (ha : a ≠ 0) : (E a).Δ ≠ 0 := by simp [Δ, b₂, b₄, b₆, b₈, ha]

private lemma eqn (a x y : ℂ) : (E a).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x := by
  simp [Affine.equation_iff]

private lemma smooth {a x y : ℂ} (ha : a ≠ 0) (eq : y ^ 2 = x ^ 3 + a * x) :
    (E a).toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (disc ha)).mp ((eqn ..).mpr eq)

private noncomputable abbrev tor {a : ℂ} (ha : a ≠ 0) : (E a).toAffine.Point :=
  .some 0 0 (smooth ha (by ring))

private noncomputable abbrev u : ℂˣ :=
  Units.mk0 (-I) (neg_ne_zero.mpr I_ne_zero)

private noncomputable abbrev rotation (a : ℂ) :
    (E a).toAffine.Point ≃+ (E a).toAffine.Point :=
  (E a).stabilizerAddEquiv
    ⟨⟨u, 0, 0, 0⟩, by
      rw [MulAction.mem_stabilizer_iff, variableChange_def]
      ext <;>
        simp [u, Units.val_inv_eq_inv_val, inv_neg,
          show I ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, I_sq]; norm_num]⟩

private lemma recSome {W : Affine ℂ} {x y x' y' : ℂ} (h : W.Nonsingular x y) (hx : x = x')
    (hy : y = y') :
    ∃ h' : W.Nonsingular x' y', Affine.Point.some x y h = .some x' y' h' := by
  subst x'
  subst y'; exact ⟨h, rfl⟩

private lemma rotpt {a x y : ℂ} (h : (E a).toAffine.Nonsingular x y) :
    ∃ h' : (E a).toAffine.Nonsingular (-x) (I * y),
      rotation a (.some x y h) = .some _ _ h' := by
  rw [rotation, stabilizerAddEquiv_some]
  have h2 : (u.val : ℂ) ^ 2 = -1 := by dsimp [u]; rw [neg_sq, I_sq]
  have h3 : (u.val : ℂ) ^ 3 = I := by rw [pow_succ, h2]; dsimp [u]; ring
  have e1 : (u.val : ℂ) ^ 2 * x + 0 = -x := by rw [h2]; ring
  have e2 : (u.val : ℂ) ^ 3 * y + (u.val : ℂ) ^ 2 * 0 * x + 0 = I * y := by rw [h3]; ring
  exact recSome _ e1 e2

private noncomputable abbrev alpha (a : ℂ) :
    (E a).toAffine.Point →+ (E a).toAffine.Point :=
  AddMonoidHom.id _ + (rotation a).toAddMonoidHom

private noncomputable def absc {a : ℂ} : (E a).toAffine.Point → Option ℂ
  | .zero => none
  | .some x _ _ => some x

private noncomputable def invol (a : ℂ) : Option ℂ → Option ℂ
  | none => Option.some 0
  | Option.some x => if x = 0 then none else Option.some (a / x)

private noncomputable def quotX (a : ℂ) : Option ℂ → Option ℂ
  | none => none
  | Option.some x => if x = 0 then none else Option.some (-I * (x + a / x) / 2)

private lemma twiceRot (a : ℂ) (P : (E a).toAffine.Point) :
    rotation a (rotation a P) = -P := by
  cases P with
  | zero =>
    change rotation a (rotation a 0) = -0
    rw [_root_.map_zero, _root_.map_zero, _root_.neg_zero]
  | some x y h =>
    obtain ⟨h', e⟩ := rotpt h; obtain ⟨h'', e'⟩ := rotpt h'
    rw [e, e', neg_some, some.injEq]; simp [Affine.negY, ← mul_assoc, I_mul_I]

private lemma squareAlpha (a : ℂ) (P : (E a).toAffine.Point) :
    alpha a (alpha a P) = 2 • rotation a P := by
  change P + rotation a P + rotation a (P + rotation a P) = _
  rw [map_add, twiceRot, two_nsmul]; abel

private lemma kernel {a : ℂ} (ha : a ≠ 0) (P : (E a).toAffine.Point) :
    alpha a P = 0 ↔ P = 0 ∨ P = tor ha := by
  cases P with
  | zero => change alpha a 0 = 0 ↔ (0 : (E a).toAffine.Point) = 0 ∨ _; simp
  | some x y h =>
    obtain ⟨h', e⟩ := rotpt h
    change Affine.Point.some x y h + rotation a (.some _ _ h) = 0 ↔ _
    rw [add_eq_zero_iff_neg_eq, e, neg_some, some.injEq]; constructor
    · rintro ⟨xx, _⟩; have xz : x = 0 := by linear_combination xx / 2
      have ey := (eqn ..).mp h.1; have yz : y = 0 := by rw [xz] at ey; simpa using ey
      right; rw [some.injEq]; exact ⟨xz, yz⟩
    · rintro (h0 | hT)
      · exact (some_ne_zero h h0).elim
      · obtain ⟨rfl, rfl⟩ := some.inj hT; simp [Affine.negY]

private lemma xrule {a : ℂ} (ha : a ≠ 0) (P : (E a).toAffine.Point) :
    absc (alpha a P) = quotX a (absc P) := by
  cases P with
  | zero => change absc (alpha a 0) = none; rw [_root_.map_zero]; rfl
  | some x y h =>
    obtain ⟨h', e⟩ := rotpt h; by_cases xz : x = 0
    · have ey := (eqn ..).mp h.1; have yz : y = 0 := by rw [xz] at ey; simpa using ey
      have t : Affine.Point.some _ _ h = tor ha := by rw [some.injEq]; exact ⟨xz, yz⟩
      rw [(kernel ha _).mpr (Or.inr t)]; simp [absc, quotX, xz]
    · change absc ((Affine.Point.some _ _ h) + rotation a (.some _ _ h)) = _
      rw [e, add_of_X_ne (by intro v; apply xz; linear_combination v / 2 : x ≠ -x)]
      change
        Option.some ((E a).toAffine.addX x (-x) ((E a).toAffine.slope x (-x) y (I * y))) =
          quotX a (Option.some x)
      rw [Affine.slope_of_X_ne (by intro v; apply xz; linear_combination v / 2 : x ≠ -x)]
      simp only [quotX, ite_eq_right xz, Option.some.injEq, Affine.addX, zero_mul,
        add_zero, sub_zero]
      have ey := (eqn ..).mp h.1; field_simp; ring_nf; simp only [I_sq]; ring_nf at ey ⊢
      linear_combination (norm := ring_nf) -4 * I * ey

private lemma pairX {a x z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) :
    -I * (x + a / x) / 2 = -I * (z + a / z) / 2 ↔ z = x ∨ z = a / x := by
  constructor
  · intro h
    have eq : (z - x) * (z * x - a) = 0 := by field_simp at h; linear_combination h
    rcases mul_eq_zero.mp eq with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr ((eq_div_iff hx).mpr (sub_eq_zero.mp h))
  · rintro (rfl | rfl)
    · rfl
    · have na : a ≠ 0 := fun e => hz (by simp [e]); field_simp; ring

private lemma fibre {a : ℂ} (ha : a ≠ 0) (x z : Option ℂ) :
    quotX a z = quotX a x ↔ z = x ∨ z = invol a x := by
  cases x with
  | none => cases z <;> simp [quotX, invol]
  | some x =>
    by_cases hx : x = 0
    · subst x; cases z <;> simp [quotX, invol]
    cases z with
    | none => simp [quotX, invol, hx]
    | some z =>
      by_cases hz : z = 0
      · subst z; simp [quotX, invol, hx, Ne.symm hx, Ne.symm (div_ne_zero ha hx)]
      · simpa only [quotX, invol, ite_eq_right hx, ite_eq_right hz,
          Option.some.injEq] using
          (show -I * (z + a / z) / 2 = -I * (x + a / x) / 2 ↔ z = x ∨ z = a / x from
            eq_comm.trans (pairX hx hz))

private lemma onSur {a : ℂ} (ha : a ≠ 0) (x : ℂ) :
    ∃ r : ℂ, r ≠ 0 ∧ -I * (r + a / r) / 2 = x := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-x ^ 2 - a) (by decide : 0 < 2)
  let r := I * x + s
  have e : r ^ 2 - 2 * I * x * r + a = 0 := by
    dsimp [r]
    linear_combination hs - x ^ 2 * I_sq
  have nr : r ≠ 0 := fun h => ha (by simpa [h] using e); refine ⟨r, nr, ?_⟩; field_simp
  linear_combination -I * e - 2 * r * x * I_sq

private lemma onto {a : ℂ} (ha : a ≠ 0) : Function.Surjective (alpha a) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_zero _⟩
  obtain ⟨r, nr, eq⟩ := onSur ha x
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (r ^ 3 + a * r) (by decide : 0 < 2)
  let P := Affine.Point.some r v (smooth ha hv); have hx := xrule ha P
  change absc (alpha a P) = quotX a (Option.some r) at hx
  rw [quotX, ite_eq_right nr, eq] at hx
  generalize hQ : alpha a P = Q at hx
  cases Q with
  | zero => contradiction
  | some x' y' h' =>
    have same : x' = x := Option.some.inj hx
    rcases (X_eq_iff (h₁ := h') (h₂ := h)).mp same with e | e
    · exact ⟨P, hQ.trans e⟩
    · exact ⟨-P, by rw [map_neg, hQ, e, neg_neg]⟩

private lemma translateX {a : ℂ} (ha : a ≠ 0) (P : (E a).toAffine.Point) :
    absc (P + tor ha) = invol a (absc P) := by
  cases P with
  | zero => change absc (0 + tor ha) = _; rw [zero_add]; rfl
  | some x y h =>
    by_cases nz : x = 0
    · have ey := (eqn ..).mp h.1; have yz : y = 0 := by rw [nz] at ey; simpa using ey
      subst x; subst y; rw [add_self_of_Y_eq (by simp [Affine.negY])]; simp [absc, invol]
    · rw [add_of_X_ne (h₂ := smooth ha (by ring : (0 : ℂ) ^ 2 = 0 ^ 3 + a * 0)) nz]
      change
        Option.some ((E a).toAffine.addX x 0 ((E a).toAffine.slope x 0 y 0)) =
          invol a (Option.some x)
      rw [Affine.slope_of_X_ne nz]
      simp only [invol, ite_eq_right nz, Option.some.injEq, Affine.addX, sub_zero,
        zero_mul, add_zero]
      have ey := (eqn ..).mp h.1; field_simp; linear_combination ey

private lemma branch {a : ℂ} (ha : a ≠ 0) (x : Option ℂ) :
    invol a x = x ↔
      ∃ z : ℂ, x = Option.some z ∧ z ^ 2 = a ∧ quotX a x = Option.some (-I * z) := by
  cases x with
  | none => simp [invol]
  | some x =>
    by_cases hx : x = 0
    · subst x; simp [invol, Ne.symm ha]
    · simp only [invol, quotX, ite_eq_right hx, Option.some.injEq, exists_eq_left']
      constructor
      · intro eq; exact ⟨by rw [pow_two, ← (div_eq_iff hx).mp eq], by rw [eq]; ring⟩
      · rintro ⟨eq, _⟩; apply (div_eq_iff hx).mpr; rw [← eq, pow_two]

private lemma deck {L : Type*} [Field L] (a x z : L) (hx : x ≠ 0) (hz : z ≠ 0) :
    z + a / z = x + a / x ↔ z = x ∨ z = a / x := by
  constructor
  · intro e
    have eq : (z - x) * (z * x - a) = 0 := by field_simp at e; linear_combination e
    rcases mul_eq_zero.mp eq with t | t
    · exact Or.inl (sub_eq_zero.mp t)
    · exact Or.inr ((eq_div_iff hx).mpr (sub_eq_zero.mp t))
  · rintro (rfl | rfl)
    · rfl
    · have na : a ≠ 0 := fun e => hz (by simp [e]); field_simp; ring

/-- **The degree-two isogeny obtained from the order-four rotation.**
On the complex cubic $y^2=x^3+ax$, add the point $(-x,iy)$ to $(x,y)$. This gives a
surjective endomorphism whose kernel consists of infinity and $(0,0)$. Its square is twice
the rotation. On abscissas the map is $x\mapsto-i(x+a/x)/2$. Translation by the kernel point
induces $x\mapsto a/x$, exchanging zero and infinity. Its two fixed points have $x^2=a$ and
map to $-ix$. Every other fiber on abscissas has two elements.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, III, Example 3.18(a), p. 100, gives the rotation. The quotient, kernel, fiber and
branch formulas are derived here.
-/
public theorem lemniscatic_one_plus_i_isogeny_and_abscissa_quotient (a : ℂ) (ha : a ≠ 0) :
    let W : WeierstrassCurve ℂ := ⟨0, 0, 0, a, 0⟩
    let Xc : W.toAffine.Point → Option ℂ := fun
      | .zero => none
      | .some x _ _ => Option.some x
    let D : Option ℂ → Option ℂ := fun
      | none => Option.some 0
      | Option.some x => if x = 0 then none else Option.some (a / x)
    let Q : Option ℂ → Option ℂ := fun
      | none => none
      | Option.some x => if x = 0 then none else Option.some (-I * (x + a / x) / 2)
    ∃ (ht : W.toAffine.Nonsingular 0 0) (R : W.toAffine.Point ≃+ W.toAffine.Point) (A :
      W.toAffine.Point →+ W.toAffine.Point),
      let T := Affine.Point.some 0 0 ht
      (∀ (x y : ℂ) (h : W.toAffine.Nonsingular x y),
          ∃ h' : W.toAffine.Nonsingular (-x) (I * y), R (.some x y h) = .some _ _ h') ∧
        Function.Surjective A ∧
          (∀ P,
              A P = P + R P ∧
                A (A P) = 2 • R P ∧
                  (A P = 0 ↔ P = 0 ∨ P = T) ∧
                    Xc (A P) = Q (Xc P) ∧ Xc (P + T) = D (Xc P)) ∧
            (∀ P P', A P' = A P ↔ P' = P ∨ P' = P + T) ∧
              Function.Surjective Q ∧
                (∀ x z, Q z = Q x ↔ z = x ∨ z = D x) ∧
                  (∀ x,
                      D x = x ↔
                        ∃ z : ℂ,
                          x = Option.some z ∧ z ^ 2 = a ∧ Q x = Option.some (-I * z)) ∧
                    let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C a
                    P.natDegree = 2 ∧
                      IsCoprime P Polynomial.X ∧
                        ∀ z : RatFunc ℂ,
                          z ≠ 0 →
                            (z + RatFunc.C a / z = RatFunc.X + RatFunc.C a / RatFunc.X ↔
                              z = RatFunc.X ∨ z = RatFunc.C a / RatFunc.X) := by
  intro W Xc D Q
  have eX : Xc = absc (a := a) := by funext x; cases x <;> rfl
  have eD : D = invol a := by funext x; cases x <;> rfl
  have eQ : Q = quotX a := by funext x; cases x <;> rfl
  rw [eX, eD, eQ]
  refine
    ⟨_, rotation a, alpha a, fun _ _ h => rotpt h, onto ha, fun P =>
      ⟨rfl, squareAlpha a P, kernel ha P, xrule ha P, translateX ha P⟩, ?_, ?_, fibre ha,
      branch ha, Polynomial.natDegree_X_pow_add_C, ?_, fun z nz =>
      deck _ _ _ RatFunc.X_ne_zero nz⟩
  · intro P P'; rw [← sub_eq_zero, ← map_sub, kernel ha, sub_eq_zero, sub_eq_iff_eq_add]
    simp only [add_comm]
  · rintro (_ | x)
    · exact ⟨none, rfl⟩
    · obtain ⟨z, nz, e⟩ := onSur ha x
      exact ⟨Option.some z, by rw [quotX, ite_eq_right nz, e]⟩
  · refine ⟨Polynomial.C a⁻¹, -(Polynomial.C a⁻¹ * Polynomial.X), ?_⟩; ring_nf
    simp [← map_mul, ha]


end WeierstrassCurve
