/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_EllipticCurve_FunctionFieldPullback.lean`
in https://github.com/anthropics/fermats-last-theorem
at commit 6e837e75355538c7f80bab5b956861e86c4eacc2:
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits Mathlib as a whole:
https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The adapted portions generalize declarations of
`MathlibExt/AlgebraicGeometry/EllipticCurve/FunctionFieldPullback.lean` (adapted from that source)
from points over the function field of `W` to points over any field over `F`.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny
public import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Norm.Basic

/-!
# The pullback of functions along an isogeny, and its degree

Let `W₁` and `W₂` be elliptic curves over a field `F`, and let `φ : W₁ → W₂` be a nonzero
isogeny (`WeierstrassCurve.Isogeny`), encoded by a point `(f, g)` of `W₂` over the function field
`F(W₁)` whose `x`-coordinate `f` has a pole at the origin of `W₁`. This file defines the pullback
of functions `φ^* : F(W₂) → F(W₁)`, the `F`-algebra map sending `x ↦ f` and `y ↦ g`
(`WeierstrassCurve.Isogeny.pullback`), and the degree of `φ`, the dimension of `F(W₁)` over the
image of `φ^*` (`WeierstrassCurve.Isogeny.degree`, with `degree 0 = 0`).

## Main results

* `WeierstrassCurve.coordinateRingEval_injective`: for a point `(f, g)` of `W` over a field
  `L ⊇ F` with `f` transcendental over `F`, the `F`-algebra map `F[W] → L`, `x ↦ f`, `y ↦ g`, is
  injective.
* `WeierstrassCurve.Isogeny.map_pullback_genericPoint`: `φ^*` sends the generic point `(x, y)` of
  `W₂` to the point `(f, g)` that encodes `φ`.
* `WeierstrassCurve.Isogeny.pullback_id`, `WeierstrassCurve.Isogeny.degree_id`: the identity
  pulls back to the identity and has degree `1`.
* `WeierstrassCurve.Isogeny.pullback_zsmul`, `WeierstrassCurve.Isogeny.degree_zsmul`:
  over an algebraically closed field `F`, for `n ≠ 0` in `F`, multiplication by `n` pulls back to
  `WeierstrassCurve.Affine.mulPull` and has degree `n²`.

## Proof

For injectivity, write an element of `F[W]` as `p(x) + q(x) y`. If it maps to `0`, the norm
`N = p² - p q (a₁ x + a₃) - q² (x³ + a₂ x² + a₄ x + a₆)` vanishes at `f`, since
`N(f) = (p(f) + q(f) g) (p(f) - q(f) (g + a₁ f + a₃))` by the equation of `W`; as `f` is
transcendental, `N = 0`, so `p = q = 0`. A function `f` with a pole at the origin is transcendental
by Mathlib's `Valuation.transcendental_of_ne_one`, as the valuation at the origin
(`WeierstrassCurve.valuationAtInfinity`) is trivial on the constants.
-/

@[expose] public noncomputable section

namespace WeierstrassCurve

open Polynomial

variable {F : Type*} [Field F]

-- Use the decidable equality on function fields that `MulGood` and `genericPoint` are stated
-- with, rather than the one `FractionRing.instDecidableEq` derives from `DecidableEq F`.
attribute [local instance high] Affine.instDecidableEqFunctionField

section Eval

variable (W : WeierstrassCurve F) {L : Type*} [Field L] [Algebra F L]

private theorem evalEval_baseChange_polynomial' (x y : L) :
    (Affine.baseChange W L).polynomial.evalEval x y =
      (Affine.baseChange W F).polynomial.eval₂ (aeval (R := F) x).toRingHom y := by
  rw [Affine.baseChange_polynomial W (Algebra.ofId F L), evalEval, eval_map]
  have h := hom_eval₂ (Affine.baseChange W F).polynomial (mapRingHom (Algebra.ofId F L : F →+* L))
    (evalRingHom x) (C y)
  simp only [coe_evalRingHom, eval_C] at h
  rw [h]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, coe_evalRingHom,
      eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    rfl
  · simp

/-- The coordinates `(f, g)` of a nonzero point of `W` over `L` satisfy the Weierstrass equation
of `W`, read as a polynomial over `F[X]` evaluated at `X = f`, `Y = g`. -/
theorem eval₂_polynomial_of_ne_zero {Q : (Affine.baseChange W L).Point} (hQ : Q ≠ 0) :
    (Affine.baseChange W F).polynomial.eval₂ (aeval (R := F) Q.xc).toRingHom Q.yc = 0 := by
  rw [← evalEval_baseChange_polynomial']
  exact (Affine.Point.nonsingular_xc_yc hQ).left

/-- **Evaluation at a point over a field extension.** For a Weierstrass curve `W` over a field `F`,
a field `L` over `F` and a nonzero point `Q` of `W` over `L`, that is, a nonsingular affine point
`(f, g)` with `f, g ∈ L`, the `F`-algebra map from the coordinate ring `F[W]` of `W` to `L` sending
`x` to `f` and `y` to `g` (Mathlib's `AdjoinRoot.liftAlgHom`). It generalizes
`WeierstrassCurve.Affine.pointHom`, which is stated for a point over the function field of `W`, to
a point over any field over `F`. -/
def coordinateRingEval (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) :
    (Affine.baseChange W F).CoordinateRing →ₐ[F] L :=
  AdjoinRoot.liftAlgHom _ (aeval (R := F) Q.xc) Q.yc (eval₂_polynomial_of_ne_zero W hQ)

/-- `coordinateRingEval` on the class of a polynomial `G(X, Y)`: the value is `G(f, g)`. -/
theorem coordinateRingEval_mk (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0)
    (g : F[X][X]) :
    coordinateRingEval W Q hQ (Affine.CoordinateRing.mk (Affine.baseChange W F) g) =
      g.eval₂ (aeval (R := F) Q.xc).toRingHom Q.yc :=
  AdjoinRoot.liftAlgHom_mk _ _ _ _ g

/-- `coordinateRingEval` on the class of a polynomial `p(x)`: the value is `p(f)`. -/
@[simp]
theorem coordinateRingEval_of (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) (p : F[X]) :
    coordinateRingEval W Q hQ (AdjoinRoot.of _ p) = aeval Q.xc p :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ p

/-- `coordinateRingEval` sends the root `y` to `g`. -/
@[simp]
theorem coordinateRingEval_root (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) :
    coordinateRingEval W Q hQ (AdjoinRoot.root _) = Q.yc :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `coordinateRingEval` sends `x` to `f`. -/
theorem coordinateRingEval_mk_C_X (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) :
    coordinateRingEval W Q hQ (Affine.CoordinateRing.mk (Affine.baseChange W F) (C X)) = Q.xc := by
  rw [coordinateRingEval_mk, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

/-- `coordinateRingEval` sends `y` to `g`. -/
theorem coordinateRingEval_mk_Y (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) :
    coordinateRingEval W Q hQ (Affine.CoordinateRing.mk (Affine.baseChange W F) X) = Q.yc := by
  rw [coordinateRingEval_mk, eval₂_X]

/-- `coordinateRingEval` on `p(x) + q(x) y`: the value is `p(f) + q(f) g`. -/
theorem coordinateRingEval_smul_basis (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0)
    (p q : F[X]) :
    coordinateRingEval W Q hQ
        (p • 1 + q • Affine.CoordinateRing.mk (Affine.baseChange W F) X) =
      aeval Q.xc p + aeval Q.xc q * Q.yc := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul, AdjoinRoot.algebraMap_eq,
    coordinateRingEval_mk, eval₂_X, coordinateRingEval_of, coordinateRingEval_of]

/-- **Evaluation at a point with transcendental `x`-coordinate is injective.** For a Weierstrass
curve `W` over a field `F` and a nonzero point `(f, g)` of `W` over a field `L ⊇ F`, if `f` is
transcendental over `F` then the map `F[W] → L`, `x ↦ f`, `y ↦ g` (`coordinateRingEval`) is
injective. -/
theorem coordinateRingEval_injective (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0)
    (htr : Transcendental F Q.xc) : Function.Injective (coordinateRingEval W Q hQ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  rw [coordinateRingEval_smul_basis] at hz
  have heq := (Affine.equation_iff _ _).mp (Affine.Point.nonsingular_xc_yc hQ).left
  have hN : aeval Q.xc (Algebra.norm F[X]
      (p • 1 + q • Affine.CoordinateRing.mk (Affine.baseChange W F) X)) = 0 := by
    rw [Affine.CoordinateRing.norm_smul_basis]
    simp only [map_sub, map_mul, map_pow, map_add, aeval_C, aeval_X]
    have ha : ∀ a : F, algebraMap F L (algebraMap F F a) = algebraMap F L a := fun a => rfl
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      map_a₆, ha] at heq ⊢
    have key : ∀ A₁ A₂ A₃ A₄ A₆ P P' x y : L,
        y ^ 2 + A₁ * x * y + A₃ * y = x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆ → P + P' * y = 0 →
        P ^ 2 - P * P' * (A₁ * x + A₃) - P' ^ 2 * (x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆) = 0 := by
      intro A₁ A₂ A₃ A₄ A₆ P P' x y he hz
      linear_combination (P - P' * (y + A₁ * x + A₃)) * hz + P' ^ 2 * he
    exact key _ _ _ _ _ _ _ _ _ heq hz
  have hN0 : Algebra.norm F[X]
      (p • 1 + q • Affine.CoordinateRing.mk (Affine.baseChange W F) X) = 0 := by
    by_contra h
    exact htr ⟨_, h, hN⟩
  exact (Algebra.norm_eq_zero_iff (R := F[X])).mp hN0

end Eval

/-- The valuation at the origin of a Weierstrass curve `W` over `F` is trivial on the constants
`F`. -/
instance isTrivialOn_valuationAtInfinity (W : WeierstrassCurve F) :
    W.valuationAtInfinity.IsTrivialOn F :=
  ⟨fun c hc => by
    rw [IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing]
    exact W.valuationAtInfinity_algebraMap_constant hc⟩

namespace Isogeny

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- The point of a nonzero isogeny is not the point at infinity. -/
theorem point_ne_zero {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) : φ.point ≠ 0 :=
  fun h => hφ (ext h)

/-- The `x`-coordinate of the point of a nonzero isogeny has a pole at the origin of `W₁`. -/
theorem one_lt_valuationAtInfinity_xc {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) :
    1 < W₁.valuationAtInfinity φ.point.xc :=
  φ.isIsogeny.resolve_left (point_ne_zero hφ)

/-- **The pullback of functions along a nonzero isogeny.** For a nonzero isogeny `φ : W₁ → W₂` of
elliptic curves over a field `F`, encoded by a point `(f, g)` of `W₂` over `F(W₁)`, the
`F`-algebra map `φ^* : F(W₂) → F(W₁)` of function fields sending `x` to `f` and `y` to `g`. It is
the extension to fraction fields of `coordinateRingEval`, which is injective because `f` has a
pole at the origin of `W₁` and is therefore transcendental over `F`. -/
def pullback (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) :
    (Affine.baseChange W₂ F).FunctionField →ₐ[F] (Affine.baseChange W₁ F).FunctionField :=
  IsFractionRing.liftAlgHom (coordinateRingEval_injective W₂ φ.point (point_ne_zero hφ)
    (Valuation.transcendental_of_ne_one F (v := W₁.valuationAtInfinity) _
      ((Valuation.ne_zero_iff _).mp (zero_lt_one.trans (one_lt_valuationAtInfinity_xc hφ)).ne')
      (one_lt_valuationAtInfinity_xc hφ).ne'))

/-- On the coordinate ring, `φ^*` is `coordinateRingEval`. -/
theorem pullback_algebraMap (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0)
    (a : (Affine.baseChange W₂ F).CoordinateRing) :
    φ.pullback hφ (algebraMap _ _ a) = coordinateRingEval W₂ φ.point (point_ne_zero hφ) a := by
  rw [pullback, IsFractionRing.liftAlgHom_apply]
  exact IsFractionRing.lift_algebraMap _ a

/-- **The pullback recovers the rational map.** For a nonzero isogeny `φ : W₁ → W₂`, `φ^*` sends
the generic point `(x, y)` of `W₂` to the point `(f, g)` of `W₂` over `F(W₁)` that encodes `φ`. -/
theorem map_pullback_genericPoint (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) :
    Affine.Point.map (φ.pullback hφ) (Affine.genericPoint W₂ F) = φ.point := by
  conv_rhs => rw [Affine.Point.eq_some_xc_yc (point_ne_zero hφ)]
  rw [Affine.genericPoint, Affine.Point.map_some]
  congr 1
  · rw [Affine.genericX, pullback_algebraMap, coordinateRingEval_mk_C_X]
  · rw [Affine.genericY, pullback_algebraMap, coordinateRingEval_mk_Y]

open scoped Classical in
/-- **The degree of an isogeny.** For an isogeny `φ : W₁ → W₂` of elliptic curves over a field
`F`, the dimension of the function field `F(W₁)` over the image of `φ^* : F(W₂) → F(W₁)`
(`Module.finrank`, which is `0` if the extension is infinite); the zero isogeny has degree `0`.

Silverman (*The Arithmetic of Elliptic Curves*, 2nd ed., §II.2 and §III.4; cited as stated) defines
the degree over an algebraic closure `F̄`, as `[F̄(W₁) : φ^* F̄(W₂)]`; here the function fields are
taken over `F` itself. -/
def degree (φ : Isogeny W₁ W₂) : ℕ :=
  if h : φ = 0 then 0
  else Module.finrank (φ.pullback h).fieldRange (Affine.baseChange W₁ F).FunctionField

@[simp]
theorem degree_zero : (0 : Isogeny W₁ W₂).degree = 0 := by
  classical
  simp [degree]

/-- The degree of a nonzero isogeny is the `finrank` of `F(W₁)` over the image of `φ^*`. -/
theorem degree_of_ne_zero {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) :
    φ.degree =
      Module.finrank (φ.pullback hφ).fieldRange (Affine.baseChange W₁ F).FunctionField := by
  classical
  simp [degree, hφ]

/-- Two `F`-algebra endomorphisms of `F(W)` agree when they agree on `x` and `y`. -/
private theorem functionField_algHom_ext {W : WeierstrassCurve F}
    {φ ψ : (Affine.baseChange W F).FunctionField →ₐ[F] (Affine.baseChange W F).FunctionField}
    (hx : φ (Affine.genericX W F) = ψ (Affine.genericX W F))
    (hy : φ (Affine.genericY W F) = ψ (Affine.genericY W F)) : φ = ψ := by
  apply Affine.FunctionField.algHom_ext
  have := Affine.CoordinateRing.algHom_ext'
    (f := φ.comp (IsScalarTower.toAlgHom F _ (Affine.baseChange W F).FunctionField))
    (g := ψ.comp (IsScalarTower.toAlgHom F _ (Affine.baseChange W F).FunctionField)) hx hy
  exact congrArg AlgHom.toRingHom this

/-- The identity isogeny is nonzero. -/
theorem id_ne_zero (W : WeierstrassCurve F) [W.IsElliptic] : id W ≠ 0 := fun h =>
  Affine.Point.some_ne_zero (Affine.generic_nonsingular W F) (congrArg Isogeny.point h)

/-- **The identity pulls back to the identity.** -/
theorem pullback_id (W : WeierstrassCurve F) [W.IsElliptic] :
    (id W).pullback (id_ne_zero W) = AlgHom.id F _ := by
  have h := map_pullback_genericPoint (id W) (id_ne_zero W)
  rw [id_point, Affine.genericPoint, Affine.Point.map_some, Affine.Point.some.injEq] at h
  exact functionField_algHom_ext h.1 h.2

/-- **The identity has degree `1`.** -/
theorem degree_id (W : WeierstrassCurve F) [W.IsElliptic] : (id W).degree = 1 := by
  rw [degree_of_ne_zero (id_ne_zero W), pullback_id]
  have : (AlgHom.id F (Affine.baseChange W F).FunctionField).fieldRange = ⊤ :=
    AlgHom.fieldRange_eq_top.mpr Function.surjective_id
  rw [this, IntermediateField.finrank_top]

/-- Multiplication by `n` is nonzero when `n ≠ 0` in `F` (`F` algebraically closed). -/
theorem zsmul_ne_zero (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F]
    (n : ℤ) (hn : (n : F) ≠ 0) : zsmul W n hn ≠ 0 := fun h =>
  (Affine.zsmul_genericPoint_good W F hn).1 (congrArg Isogeny.point h)

/-- **Over an algebraically closed field, for `n` invertible in `F`, multiplication by `n` pulls
back to `mulPull`.** The pullback of `[n]` is `WeierstrassCurve.Affine.mulPull`. -/
theorem pullback_zsmul (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F]
    (n : ℤ) (hn : (n : F) ≠ 0) :
    (zsmul W n hn).pullback (zsmul_ne_zero W n hn) =
      Affine.mulPull W F n (Affine.zsmul_genericPoint_good W F hn) := by
  have h := map_pullback_genericPoint (zsmul W n hn) (zsmul_ne_zero W n hn)
  have h' := Affine.map_mulPull_genericPoint' W F (Affine.zsmul_genericPoint_good W F hn)
  rw [zsmul_point, zsmulPoint, ← h', Affine.genericPoint, Affine.Point.map_some,
    Affine.Point.map_some, Affine.Point.some.injEq] at h
  exact functionField_algHom_ext h.1 h.2

/-- **Over an algebraically closed field, for `n` invertible in `F`, `[n]` has degree at most
`n²`.** This follows from `WeierstrassCurve.Affine.finrank_fieldRange_mulPull_le` and
`pullback_zsmul`. -/
theorem degree_zsmul_le (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F]
    (n : ℤ) (hn : (n : F) ≠ 0) : (zsmul W n hn).degree ≤ n.natAbs ^ 2 := by
  rw [degree_of_ne_zero (zsmul_ne_zero W n hn), pullback_zsmul]
  exact (Affine.finrank_fieldRange_mulPull_le W (Affine.zsmul_genericPoint_good W F hn)).2

/-- **Over an algebraically closed field, for `n` invertible in `F`, multiplication by `n` has
degree `n²`.** Let `W` be an elliptic curve over an algebraically closed field `F` and `n` an
integer with `n ≠ 0` in `F`. The isogeny `[n] : W → W`
(`WeierstrassCurve.Isogeny.zsmul`) has degree `n²`, by
`WeierstrassCurve.Affine.finrank_fieldRange_mulPull` and `pullback_zsmul`. -/
theorem degree_zsmul (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F]
    (n : ℤ) (hn : (n : F) ≠ 0) : (zsmul W n hn).degree = n.natAbs ^ 2 := by
  rw [degree_of_ne_zero (zsmul_ne_zero W n hn), pullback_zsmul]
  exact Affine.finrank_fieldRange_mulPull W hn _

end Isogeny

end WeierstrassCurve
