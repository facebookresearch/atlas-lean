/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic

/-!
# Flex tangents and marked points of order three

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Exercise 3.3.
-/
open Polynomial
namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {K : Type*} [Field K]
private abbrev shortM (a b : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, a, b⟩

private noncomputable abbrev cut (a b c d : K) : K[X] :=
  X ^ 3 + C a * X + C b - (C c * X + C d) ^ 2

private lemma coeffs (a b c d r : K) :
    cut a b c d = (X - C r) ^ 3 ↔
      3 * r = c ^ 2 ∧ a = 2 * c * d + 3 * r ^ 2 ∧ b = d ^ 2 - r ^ 3 := by
  let g : Cubic K := ⟨1, -c ^ 2, a - 2 * c * d, b - d ^ 2⟩
  let h : Cubic K := ⟨1, -3 * r, 3 * r ^ 2, -r ^ 3⟩
  have eg : g.toPoly = cut a b c d := by
    dsimp [g, cut, Cubic.toPoly]
    simp only [map_one, map_neg, map_sub, map_mul, map_pow, map_ofNat]; ring
  have eh : h.toPoly = (X - C r) ^ 3 := by
    dsimp [h, Cubic.toPoly]
    simp only [map_one, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [← eg, ← eh, Cubic.toPoly_injective]; constructor
  · intro eq; have eb := congrArg Cubic.b eq; have ec := congrArg Cubic.c eq
    have ed := congrArg Cubic.d eq; dsimp [g, h] at eb ec ed
    exact ⟨by linear_combination eb, by linear_combination ec, by linear_combination ed⟩
  · rintro ⟨eb, ec, ed⟩; have v1 : -c ^ 2 = -3 * r := by linear_combination eb
    have v2 : a - 2 * c * d = 3 * r ^ 2 := by linear_combination ec
    have v3 : b - d ^ 2 = -r ^ 3 := by linear_combination ed
    change Cubic.mk 1 _ _ _ = Cubic.mk 1 _ _ _; rw [v1, v2, v3]

private lemma moved (a b c d r : K) (eq : cut a b c d = (X - C r) ^ 3) :
    let u := c * r + d
    let v : VariableChange K := ⟨1, r, c, u⟩
    let W : WeierstrassCurve K := ⟨2 * c, 0, 2 * u, 0, 0⟩
    v • shortM a b = W ∧ W.Δ = 16 * u ^ 3 * (4 * c ^ 3 - 27 * u) := by
  intro u v W; obtain ⟨e, f, g⟩ := (coeffs ..).mp eq; constructor
  · rw [variableChange_def]
    ext <;> simp only [v, u, W, inv_one, Units.val_one, one_pow, one_mul, mul_zero,
      zero_add, add_zero, sub_zero] <;>
      first
      | linear_combination e
      | linear_combination f + 2 * r * e
      | linear_combination g + r * f + r ^ 2 * e
  · simp [W, Δ, b₂, b₄, b₆, b₈]; ring

variable [NeZero (3 : K)]

private lemma params (a b c d r : K) :
    cut a b c d = (X - C r) ^ 3 ↔
      r = c ^ 2 / 3 ∧ a = 2 * c * d + c ^ 4 / 3 ∧ b = d ^ 2 - c ^ 6 / 27 := by
  rw [coeffs]; have t3 : (3 : K) ≠ 0 := NeZero.ne _
  have t27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero _ t3
  constructor
  · rintro ⟨e, f, g⟩
    have h : r = c ^ 2 / 3 := (eq_div_iff t3).mpr (by linear_combination e)
    refine ⟨h, ?_, ?_⟩ <;> rw [h] at f g <;> field_simp at f g ⊢ <;>
      first
      | linear_combination f
      | linear_combination g
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨?_, ?_, ?_⟩ <;> field_simp; ring

variable [NeZero (2 : K)]

omit [NeZero (3 : K)] in
private lemma groupRule [DecidableEq K] {a b x y : K}
    (ns : (shortM a b).toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some x y ns) = 3 ↔
      ∃! cd : K × K, y = cd.1 * x + cd.2 ∧ cut a b cd.1 cd.2 = (X - C x) ^ 3 := by
  let E := (shortM a b).toAffine; let P := Affine.Point.some x y ns
  have pz : P ≠ 0 := some_ne_zero ns
  have ord : addOrderOf P = 3 ↔ P + P = -P := by
    rw [addOrderOf_eq_prime_iff]
    simp only [pz, ne_eq, not_false_eq_true, and_true, show (3 : ℕ) = 2 + 1 by decide,
      succ_nsmul, zero_nsmul, zero_add, add_eq_zero_iff_eq_neg]
  have eq : y ^ 2 = x ^ 3 + a * x + b := by simpa [shortM, Affine.equation_iff] using ns.1
  have hneg : E.negY x y = -y := by simp [E, Affine.negY]
  let c := (3 * x ^ 2 + a) / (2 * y); let d := y - c * x
  have cubic (z w : K) (hy : y = z * x + w) (h : cut a b z w = (X - C x) ^ 3) :
    2 * y * z = 3 * x ^ 2 + a := by
    obtain ⟨q, r, _⟩ := (coeffs ..).mp h
    linear_combination 2 * z * hy - r - 2 * x * q
  have slope (hy : y ≠ 0) : E.slope x x y y = c := by
    rw [Affine.slope_of_Y_ne rfl
        (by
          rw [hneg]; intro h
          exact
            hy
              ((mul_eq_zero.mp
                    (show (2 : K) * y = 0 by linear_combination h)).resolve_left
                (NeZero.ne _))),
      hneg]
    dsimp [E, shortM, c]; congr 1 <;> ring
  have twice (hy : y ≠ 0) : P + P = -P ↔ 3 * x = c ^ 2 := by
    have hn : y ≠ E.negY x y := by
      rw [hneg]; intro h
      exact
        hy
          ((mul_eq_zero.mp (show (2 : K) * y = 0 by linear_combination h)).resolve_left
            (NeZero.ne _))
    change
      Affine.Point.some x y ns + Affine.Point.some x y ns = -Affine.Point.some x y ns ↔ _
    rw [add_self_of_Y_ne hn, neg_some, some.injEq]
    change
      E.addX x x (E.slope x x y y) = x ∧ E.addY x x y (E.slope x x y y) = E.negY x y ↔ _
    rw [slope hy]; have ex : E.addX x x c = c ^ 2 - x - x := by simp [E, Affine.addX]
    rw [ex]; constructor
    · rintro ⟨h, _⟩; linear_combination -h
    · intro h; have xx : c ^ 2 - x - x = x := by linear_combination -h
      refine ⟨xx, ?_⟩
      simp only [Affine.addY, Affine.negAddY, ex, xx, sub_self, mul_zero, zero_add]
  rw [ord]; constructor
  · intro h
    have ny : y ≠ 0 := by
      intro e; have nn : y = E.negY x y := by rw [hneg, e, _root_.neg_zero]
      have zz : P + P = 0 := add_self_of_Y_eq nn; rw [zz] at h
      exact pz (neg_eq_zero.mp h.symm)
    have side := (twice ny).mp h
    have dd : c * (2 * y) = 3 * x ^ 2 + a :=
      (div_mul_cancel₀ _ (mul_ne_zero (NeZero.ne _) ny))
    have lon : y = c * x + d := by dsimp [d]; ring
    refine ⟨(c, d), ⟨lon, (coeffs ..).mpr ⟨side, ?_, ?_⟩⟩, ?_⟩
    · dsimp [d]; linear_combination -dd - 2 * x * side
    · dsimp [d]; linear_combination -eq + x * dd + x ^ 2 * side
    · rintro ⟨z, w⟩ ⟨ey, eh⟩
      have ez : z = c :=
        (eq_div_iff (mul_ne_zero (NeZero.ne _) ny)).mpr
          (by linear_combination cubic z w ey eh)
      apply Prod.ext ez; change w = d; change y = z * x + w at ey; rw [ez] at ey
      dsimp [d]; linear_combination -ey
  · rintro ⟨⟨z, w⟩, ⟨ey, eh⟩, _⟩; have der := cubic z w ey eh
    have ny : y ≠ 0 := by
      intro e; obtain ⟨_, df⟩ := ns
      apply df.elim <;> intro df' <;> apply df' <;>
            simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY,
              shortM] <;>
          rw [e] at der ⊢ <;>
        first
        | linear_combination der
        | ring
    have ez : z = c :=
      (eq_div_iff (mul_ne_zero (NeZero.ne _) ny)).mpr (by linear_combination der)
    rw [twice ny, ← ez]; exact ((coeffs ..).mp eh).1

/-- **Rational flex lines on a short elliptic curve.**
For the short equation $y^2=x^3+ax+b$, a line $y=cx+d$ meets the curve three times
at the same point precisely when $a=2cd+c^4/3$ and $b=d^2-c^6/27$. Its abscissa
is $c^2/3$. At every rational point of exact order three there is exactly one such line;
conversely, a point admitting one has exact order three. Translating that point to the
origin and its tangent to the horizontal axis gives the equation
$Y^2+2cXY+2uY=X^3$, where $u$ is the original ordinate.

Source: posed as an exercise in J. S. Milne,
[*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition,
I, Exercise 3.3, p. 27. The translated equation and its discriminant are derived here.
-/
public theorem short_cubic_flex_lines_classify_marked_three_torsion [DecidableEq K]
    (a b : K) (non : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).Δ ≠ 0) :
    let E : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
    let G (c d : K) : K[X] := X ^ 3 + C a * X + C b - (C c * X + C d) ^ 2
    (∀ c d r : K,
        G c d = (X - C r) ^ 3 ↔
          r = c ^ 2 / 3 ∧ a = 2 * c * d + c ^ 4 / 3 ∧ b = d ^ 2 - c ^ 6 / 27) ∧
      (∀ (x y : K) (h : E.toAffine.Nonsingular x y),
          addOrderOf (Affine.Point.some x y h) = 3 ↔
            ∃! cd : K × K, y = cd.1 * x + cd.2 ∧ G cd.1 cd.2 = (X - C x) ^ 3) ∧
        ∀ c d r : K,
          G c d = (X - C r) ^ 3 →
            let u := c * r + d
            let V : VariableChange K := ⟨1, r, c, u⟩
            let W : WeierstrassCurve K := ⟨2 * c, 0, 2 * u, 0, 0⟩
            V • E = W ∧
              W.Δ = 16 * u ^ 3 * (4 * c ^ 3 - 27 * u) ∧
                ∃ h : E.toAffine.Nonsingular r u,
                  addOrderOf (Affine.Point.some r u h) = 3 := by
  intro E G; refine ⟨params a b, fun _ _ ns => groupRule ns, ?_⟩; intro c d r eq u V W
  obtain ⟨mv, ds⟩ := moved a b c d r eq; refine ⟨mv, ds, ?_⟩
  have on := congrArg (Polynomial.eval r) eq
  have ns : E.toAffine.Nonsingular r u :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero non).mp
      (by rw [Affine.equation_iff]; simp [G, u] at on ⊢; linear_combination -on)
  refine ⟨ns, ?_⟩; rw [groupRule ns]
  have ny : u ≠ 0 := by
    have dn := variableChange_Δ E V; rw [mv, ds] at dn; intro z
    apply non; change c * r + d = 0 at z; rw [z] at dn; simpa [V] using dn.symm
  refine ⟨(c, d), ⟨rfl, eq⟩, ?_⟩; rintro ⟨s, t⟩ ⟨on', eq'⟩; have cc := (coeffs ..).mp eq
  have ss := (coeffs ..).mp eq'; change u = s * r + t at on'
  have es : c = s := by
    apply mul_right_cancel₀ (mul_ne_zero (NeZero.ne (2 : K)) ny)
    dsimp [u]; linear_combination ss.2.1 - cc.2.1 - 2 * s * on' + 2 * r * (ss.1 - cc.1)
  apply Prod.ext es.symm; change t = d; rw [← es] at on'; dsimp [u] at on'
  linear_combination -on'


end WeierstrassCurve
