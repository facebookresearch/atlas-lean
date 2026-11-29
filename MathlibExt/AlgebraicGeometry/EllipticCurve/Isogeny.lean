/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldPullback
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LocalRingAtInfinity

import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul

/-!
# Isogenies of elliptic curves, as rational maps

Let `W₁` and `W₂` be elliptic curves over a field `F`, that is, Weierstrass curves with nonzero
discriminant (`WeierstrassCurve.IsElliptic`), and let `F(W₁)` be the function field of `W₁`
(`WeierstrassCurve.Affine.FunctionField`). This file encodes an isogeny `W₁ → W₂` as a
point `P` of `W₂` with coordinates in `F(W₁)`, that is, a rational map `W₁ ⇢ W₂`, subject to the
condition that `P` sends the origin `O₁` of `W₁` to the origin `O₂` of `W₂`:

* `P = 0`, the point at infinity of `W₂` over `F(W₁)`: this is the **zero isogeny**, the constant
  map with value `O₂`;
* or `P = (f, g)` with `f` having a pole at `O₁`, that is, `1 < v_{O₁}(f)` for the valuation at
  the point at infinity `WeierstrassCurve.valuationAtInfinity` (a pole has valuation above `1` in
  that convention). This is the condition `O₁ ↦ O₂`: the map `(f, g)` sends `O₁` to the point at
  infinity of `W₂` exactly when `f` has a pole there.

`WeierstrassCurve.IsIsogeny` is that condition and `WeierstrassCurve.Isogeny` the structure of a
point with it. The file constructs:

* the zero isogeny (`WeierstrassCurve.Isogeny.zero`);
* the identity (`WeierstrassCurve.Isogeny.id`, the generic point `(x, y)` of `W`);
* multiplication by `n` (`WeierstrassCurve.Isogeny.zsmul`, the point `n • (x, y)`, over an
  algebraically closed field with `n ≠ 0` in `F`);
* the conjugate `φ^σ : W₁^σ → W₂^σ` of an isogeny by a ring automorphism `σ` of `F`
  (`WeierstrassCurve.Isogeny.conj`), applying `σ` to the coefficients of the rational map through
  the field map `F(W₁) → F(W₁^σ)` (`WeierstrassCurve.Isogeny.conjFunctionField`), which preserves
  the valuation at infinity (`WeierstrassCurve.Isogeny.valuationAtInfinity_conjFunctionField`).

Degrees, kernels, composition and the induced map of function fields `φ^*` are not defined here.

## Relation to the usual definition

In Silverman's *The Arithmetic of Elliptic Curves* (2nd ed., III.4), an isogeny is a morphism
`φ : E₁ → E₂` of elliptic curves with `φ(O) = O`. A rational map from a smooth projective curve is
a morphism (Silverman II.2.1, cited as stated), and a rational map `W₁ ⇢ W₂` is a point of `W₂`
over `F(W₁)`. This file does not prove that correspondence: no morphisms of projective curves
appear here, only the points over `F(W₁)` and the pole condition at `O₁`.

The smoothness of `W₁` is essential to the encoding, which is why `WeierstrassCurve.IsIsogeny` and
`WeierstrassCurve.Isogeny` require both curves to be elliptic. On a singular cubic the pole
condition controls the map only at the origin: for the nodal cubic `y² = x² (x + 1)` over `ℚ`,
parametrised by `t ↦ (t² - 1, t (t² - 1))`, the rational map `ν(t) ↦ ν(t + 1)` passes the pole
test, but sends the two branches `t = 1` and `t = -1` through the node to the different points
`(3, 6)` and `(-1, 0)`, so it is not a morphism.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009:
  Proposition II.2.1 and §III.4 (cited as stated).
* Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025,
  Lecture 20, proof of Theorem 20.12, p. 6, for the action of `σ` on isogenies.
-/

@[expose] public noncomputable section

namespace WeierstrassCurve

open Polynomial

variable {F : Type*} [Field F]

-- Use the decidable equality on function fields that `MulGood` and `genericPoint` are stated
-- with, rather than the one `FractionRing.instDecidableEq` derives from `DecidableEq F`.
attribute [local instance high] Affine.instDecidableEqFunctionField

/-- **The isogeny condition for a rational map.** Let `W₁` and `W₂` be elliptic curves over a
field `F` and let `P` be a point of `W₂` with coordinates in the function field `F(W₁)` of `W₁`
(a rational map `W₁ ⇢ W₂`). `IsIsogeny W₁ W₂ P` says that `P` sends the origin `O₁` of `W₁` to the
origin of `W₂`: either `P = 0` (the zero isogeny), or the `x`-coordinate of `P` has a pole at
`O₁`, that is, its valuation at the point at infinity of `W₁`
(`WeierstrassCurve.valuationAtInfinity`) is above `1`. -/
def IsIsogeny (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic]
    (P : (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).Point) : Prop :=
  P = 0 ∨ 1 < W₁.valuationAtInfinity P.xc

/-- **An isogeny of elliptic curves, as a rational map.** For elliptic curves `W₁` and `W₂`
over a field `F`, an isogeny `W₁ → W₂` is encoded here as a point `point` of `W₂` with coordinates
in the function field `F(W₁)` of `W₁` (a rational map `W₁ ⇢ W₂`) that sends the origin of `W₁` to
the origin of `W₂` (`WeierstrassCurve.IsIsogeny`): `point = 0` is the zero isogeny, and otherwise
the `x`-coordinate of `point` has a pole at the origin of `W₁`.

Silverman (III.4) defines an isogeny as a morphism `φ : E₁ → E₂` of elliptic curves with
`φ(O) = O`; by Silverman II.2.1 (cited as stated), a rational map from a smooth projective curve is
a morphism, which is the encoding used here. That equivalence is not proved here. Both curves are
required to be elliptic: on a singular cubic the pole condition does not make a rational map a
morphism (see the module documentation). -/
structure Isogeny (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] where
  /-- The rational map `W₁ ⇢ W₂`, a point of `W₂` over the function field of `W₁`. -/
  point : (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).Point
  /-- The rational map sends the origin of `W₁` to the origin of `W₂`. -/
  isIsogeny : IsIsogeny W₁ W₂ point

namespace Isogeny

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- Two isogenies are equal when their rational maps are. -/
theorem ext {φ ψ : Isogeny W₁ W₂} (h : φ.point = ψ.point) : φ = ψ := by
  cases φ; cases ψ; congr

/-- **The zero isogeny.** The constant map `W₁ → W₂` with value the origin of `W₂`, encoded by the
point at infinity `0` of `W₂` over the function field of `W₁`. -/
def zero (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] : Isogeny W₁ W₂ :=
  ⟨0, Or.inl rfl⟩

instance : Zero (Isogeny W₁ W₂) := ⟨zero W₁ W₂⟩

@[simp]
theorem zero_point : (0 : Isogeny W₁ W₂).point = 0 := rfl

/-- The `x`-coordinate `x ∈ F(W)` of a Weierstrass curve has a pole of order `2` at the origin:
its valuation at the point at infinity is `exp 2`. -/
private theorem valuationAtInfinity_genericX (W : WeierstrassCurve F) :
    W.valuationAtInfinity (Affine.genericX W F) = WithZero.exp 2 :=
  W.valuationAtInfinity_affineX

private theorem one_lt_exp_two : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp 2 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

/-- **The identity isogeny.** For an elliptic curve `W` over a field `F`, the identity `W → W`,
encoded by the generic point `(x, y)` of `W` over its function field
(`WeierstrassCurve.Affine.genericPoint`). Its `x`-coordinate `x` has a pole of order `2` at the
origin (`WeierstrassCurve.valuationAtInfinity_affineX`). -/
def id (W : WeierstrassCurve F) [W.IsElliptic] : Isogeny W W :=
  ⟨Affine.genericPoint W F, Or.inr <| by
    change 1 < W.valuationAtInfinity (Affine.genericX W F)
    rw [valuationAtInfinity_genericX]
    exact one_lt_exp_two⟩

theorem id_point (W : WeierstrassCurve F) [W.IsElliptic] :
    (id W).point = Affine.genericPoint W F := rfl

/-- The point `n • (x, y)` of `W` over its function field, where `(x, y)` is the generic point
`WeierstrassCurve.Affine.genericPoint`: the rational map `[n] : W ⇢ W`. -/
def zsmulPoint (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F] (n : ℤ) :=
  n • Affine.genericPoint W F

/-- `x(n • (x, y)) = Φₙ(x) / Ψₙ²(x)`, with `Ψₙ²(x) ≠ 0`, for the generic point `(x, y)` of an
elliptic curve over an algebraically closed field and `n ≠ 0` in the field. -/
private theorem xc_zsmulPoint (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F]
    [IsAlgClosed F] {n : ℤ} (hgood : Affine.MulGood W F n) :
    (zsmulPoint W n).xc =
        ((W.Φ n).map (algebraMap F (Affine.baseChange W F).FunctionField)).eval
            (Affine.genericX W F) /
          ((W.ΨSq n).map (algebraMap F (Affine.baseChange W F).FunctionField)).eval
            (Affine.genericX W F) ∧
      ((W.ΨSq n).map (algebraMap F (Affine.baseChange W F).FunctionField)).eval
        (Affine.genericX W F) ≠ 0 := by
  set L := (Affine.baseChange W F).FunctionField
  have hns := Affine.generic_nonsingular W F
  have hψ : ((W.baseChange L).ψ n).evalEval (Affine.genericX W F) (Affine.genericY W F) ≠ 0 :=
    fun h0 => hgood.1 ((Affine.Point.smul_some_eq_zero_iff (W.baseChange L) hns n).mpr h0)
  have hΦ : (W.baseChange L).Φ n = (W.Φ n).map (algebraMap F L) := W.map_Φ _ n
  have hΨ : (W.baseChange L).ΨSq n = (W.ΨSq n).map (algebraMap F L) := W.map_ΨSq _ n
  obtain ⟨y', h', hmul⟩ := Affine.Point.zsmul_some_eq_some_div (W.baseChange L) hns hψ
  refine ⟨?_, ?_⟩
  · unfold zsmulPoint
    rw [Affine.genericPoint, hmul, Affine.Point.xc_some, hΦ, hΨ]
  · rw [← hΨ, ← evalEval_ψ_sq (W.baseChange L) (Affine.generic_equation W F) n]
    exact pow_ne_zero _ hψ

/-- **Multiplication by `n` is an isogeny.** Let `W` be an elliptic curve over an algebraically
closed field `F` and `n` an integer with `n ≠ 0` in `F`. The map `[n] : W → W`, encoded by the
point `n • (x, y)` of `W` over its function field (`(x, y)` the generic point,
`WeierstrassCurve.Isogeny.zsmulPoint`), is an isogeny: the `x`-coordinate `Φₙ(x) / Ψₙ²(x)` of
`n • (x, y)` has a pole of order `2` at the origin, since `deg Φₙ = n²`, `deg Ψₙ² = n² - 1` and
`x` has a pole of order `2`. -/
def zsmul (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F] (n : ℤ)
    (hn : (n : F) ≠ 0) : Isogeny W W :=
  ⟨zsmulPoint W n, Or.inr <| by
    set L := (Affine.baseChange W F).FunctionField
    let v : Valuation L (WithZero (Multiplicative ℤ)) := W.valuationAtInfinity
    change 1 < v (zsmulPoint W n).xc
    obtain ⟨hxc, hden⟩ := xc_zsmulPoint W (Affine.zsmul_genericPoint_good W F hn)
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
    set g : F[X] →+* L := eval₂RingHom (algebraMap F L) (Affine.genericX W F)
    have hC : ∀ c : F, c ≠ 0 → v (g (C c)) = 1 := fun c hc => by
      rw [coe_eval₂RingHom, eval₂_C]
      exact W.valuationAtInfinity_algebraMap_constant hc
    have hX : v (g X) = WithZero.exp 2 := by
      rw [coe_eval₂RingHom, eval₂_X]
      exact valuationAtInfinity_genericX W
    have hΦne : W.Φ n ≠ 0 := fun h => by
      have := W.natDegree_Φ n
      rw [h, natDegree_zero] at this
      exact hn0 (Int.natAbs_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this.symm))
    have hΨne : W.ΨSq n ≠ 0 := fun h => hden (by rw [h, Polynomial.map_zero, eval_zero])
    have hvΦ := valuation_map_polynomial v g hC hX two_pos hΦne
    have hvΨ := valuation_map_polynomial v g hC hX two_pos hΨne
    rw [hxc, eval_map, eval_map]
    change 1 < v (g (W.Φ n) / g (W.ΨSq n))
    rw [Valuation.map_div, hvΦ, hvΨ, W.natDegree_Φ n, W.natDegree_ΨSq hn, ← WithZero.exp_sub]
    have h1 : 1 ≤ n.natAbs ^ 2 := Nat.one_le_pow _ _ (Int.natAbs_pos.mpr hn0)
    have : ((n.natAbs ^ 2 : ℕ) : ℤ) * 2 - ((n.natAbs ^ 2 - 1 : ℕ) : ℤ) * 2 = 2 := by
      push_cast [h1]
      ring
    rw [this]
    exact one_lt_exp_two⟩

theorem zsmul_point (W : WeierstrassCurve F) [W.IsElliptic] [IsAlgClosed F] [DecidableEq F]
    (n : ℤ) (hn : (n : F) ≠ 0) : (zsmul W n hn).point = zsmulPoint W n := rfl

/-! ### Conjugation by a field automorphism -/

open scoped Classical in
/-- The valuation at infinity of `p(x) + q(x) y ∈ A_W`: the larger of `exp (2 deg p)` (when
`p ≠ 0`) and `exp (2 deg q + 3)` (when `q ≠ 0`), as `x` and `y` have poles of orders `2` and `3`. -/
private theorem valuationAtInfinity_smul_basis (W : WeierstrassCurve F) (p q : F[X]) :
    W.valuationAtInfinity (algebraMap _ W.toAffine.FunctionField
        (p • (1 : W.toAffine.CoordinateRing) + q • Affine.CoordinateRing.mk W.toAffine X)) =
      max (if p = 0 then 0 else WithZero.exp ((p.natDegree : ℤ) * 2))
        (if q = 0 then 0 else WithZero.exp ((q.natDegree : ℤ) * 2 + 3)) := by
  set v := W.valuationAtInfinity
  set g : F[X] →+* W.toAffine.FunctionField :=
    (algebraMap _ W.toAffine.FunctionField).comp (AdjoinRoot.of W.toAffine.polynomial) with hg
  have hC : ∀ c : F, c ≠ 0 → v (g (C c)) = 1 := fun c hc ↦ by
    rw [hg, RingHom.comp_apply, W.of_C_eq_algebraMap]
    exact W.valuationAtInfinity_algebraMap_constant hc
  have hX : v (g X) = WithZero.exp 2 := W.valuationAtInfinity_affineX
  have hsum : algebraMap _ W.toAffine.FunctionField
      (p • (1 : W.toAffine.CoordinateRing) + q • Affine.CoordinateRing.mk W.toAffine X) =
        g p + g q * algebraMap _ W.toAffine.FunctionField W.affineY := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul, AdjoinRoot.algebraMap_eq]
    rfl
  have hvq : q ≠ 0 → v (g q * algebraMap _ _ W.affineY) =
      WithZero.exp ((q.natDegree : ℤ) * 2 + 3) := fun hq ↦ by
    rw [Valuation.map_mul, valuation_map_polynomial _ g hC hX (by norm_num) hq,
      W.valuationAtInfinity_affineY, ← WithZero.exp_add]
  rw [hsum]
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · simp [hp, hq]
  · rw [hp, map_zero, zero_add, hvq hq]
    simp [hq]
  · rw [hq, map_zero, zero_mul, add_zero, valuation_map_polynomial _ g hC hX (by norm_num) hp]
    simp [hp]
  · have hvp := valuation_map_polynomial _ g hC hX (by norm_num) hp
    have hne : v (g p) ≠ v (g q * algebraMap _ _ W.affineY) := by
      rw [hvp, hvq hq, Ne, WithZero.exp_inj]
      omega
    rw [Valuation.map_add_of_distinct_val _ hne, hvp, hvq hq]
    simp [hp, hq]

/-- The ring map `A_W → A_{W^σ}` applying a ring endomorphism `σ` of `F` to coefficients, on
`p(x) + q(x) y`. -/
private theorem coordinateRingMap_smul_basis (W : WeierstrassCurve F) (σ : F →+* F)
    (p q : F[X]) :
    Affine.CoordinateRing.map W.toAffine σ
        (p • (1 : W.toAffine.CoordinateRing) + q • Affine.CoordinateRing.mk W.toAffine X) =
      p.map σ • (1 : (W.map σ).toAffine.CoordinateRing) +
        q.map σ • Affine.CoordinateRing.mk (W.map σ).toAffine X := by
  rw [map_add, Affine.CoordinateRing.map_smul, Affine.CoordinateRing.map_smul, map_one,
    Affine.CoordinateRing.map_mk, Polynomial.map_X]

/-- **Conjugating functions by a field automorphism.** For a Weierstrass curve `W` over `F` and a
ring automorphism `σ` of `F`, the field map `F(W) → F(W^σ)` (`W^σ = W.map σ`) that applies `σ` to
coefficients: it sends `x ↦ x`, `y ↦ y` and a constant `c` to `σ c`. -/
def conjFunctionField (W : WeierstrassCurve F) (σ : F ≃+* F) :
    W.toAffine.FunctionField →+* (W.map σ.toRingHom).toAffine.FunctionField :=
  have hinj : Function.Injective ((algebraMap (W.map σ.toRingHom).toAffine.CoordinateRing
      (W.map σ.toRingHom).toAffine.FunctionField).comp
      (Affine.CoordinateRing.map W.toAffine σ.toRingHom)) := by
    rw [RingHom.coe_comp]
    exact (IsFractionRing.injective (W.map σ.toRingHom).toAffine.CoordinateRing
      (W.map σ.toRingHom).toAffine.FunctionField).comp
      (Affine.CoordinateRing.map_injective σ.injective)
  IsFractionRing.lift (A := W.toAffine.CoordinateRing) (K := W.toAffine.FunctionField) hinj

private theorem conjFunctionField_algebraMap (W : WeierstrassCurve F) (σ : F ≃+* F)
    (a : W.toAffine.CoordinateRing) :
    conjFunctionField W σ (algebraMap _ _ a) =
      algebraMap _ _ (Affine.CoordinateRing.map W.toAffine σ.toRingHom a) := by
  unfold conjFunctionField
  exact IsFractionRing.lift_algebraMap _ a

/-- `conjFunctionField W σ` preserves the valuation at infinity: the valuation at infinity of
`W^σ` at the conjugate of `f` is the valuation at infinity of `W` at `f`. -/
theorem valuationAtInfinity_conjFunctionField (W : WeierstrassCurve F) (σ : F ≃+* F)
    (f : W.toAffine.FunctionField) :
    (W.map σ.toRingHom).valuationAtInfinity (conjFunctionField W σ f) =
      W.valuationAtInfinity f := by
  have hcr : ∀ a : W.toAffine.CoordinateRing,
      (W.map σ.toRingHom).valuationAtInfinity (conjFunctionField W σ (algebraMap _ _ a)) =
        W.valuationAtInfinity (algebraMap _ _ a) := fun a ↦ by
    obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
    rw [conjFunctionField_algebraMap, coordinateRingMap_smul_basis,
      valuationAtInfinity_smul_basis, valuationAtInfinity_smul_basis]
    have hσ : Function.Injective σ.toRingHom := σ.injective
    simp only [natDegree_map_eq_of_injective hσ]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp [hp, hq]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
  rw [map_div₀, Valuation.map_div, Valuation.map_div, hcr, hcr]

/-- `conjFunctionField W σ` sends a constant `c` to `σ c`. -/
theorem conjFunctionField_algebraMap_const (W : WeierstrassCurve F) (σ : F ≃+* F) (c : F) :
    conjFunctionField W σ (algebraMap F _ c) = algebraMap F _ (σ c) := by
  rw [IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing W.toAffine.FunctionField c,
    conjFunctionField_algebraMap,
    IsScalarTower.algebraMap_apply F (W.map σ.toRingHom).toAffine.CoordinateRing
      (W.map σ.toRingHom).toAffine.FunctionField (σ c),
    ← W.of_C_eq_algebraMap, ← (W.map σ.toRingHom).of_C_eq_algebraMap]
  congr 1
  exact (Affine.CoordinateRing.map_mk (W' := W.toAffine) σ.toRingHom (C (C c))).trans
    (by simp; rfl)

/-- Applying `conjFunctionField W₁ σ` to the coefficients of `W₂` over the function field of
`W₁` gives `W₂^σ` over the function field of `W₁^σ`. -/
private theorem baseChange_map_conjFunctionField (W₁ W₂ : WeierstrassCurve F) (σ : F ≃+* F) :
    (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).map
        (conjFunctionField W₁ σ) =
      Affine.baseChange (W₂.map σ.toRingHom)
        (Affine.baseChange (W₁.map σ.toRingHom) F).FunctionField := by
  ext <;> exact conjFunctionField_algebraMap_const W₁ σ _

/-- **Conjugating a rational map by a field automorphism.** For Weierstrass curves `W₁`, `W₂`
over `F` and a ring automorphism `σ` of `F`, the map from points of `W₂` over `F(W₁)` to points of
`W₂^σ` over `F(W₁^σ)` applying `conjFunctionField W₁ σ` to both coordinates; it sends `0` to
`0`. -/
def conjPoint (W₁ W₂ : WeierstrassCurve F) (σ : F ≃+* F) :
    (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).Point →
      (Affine.baseChange (W₂.map σ.toRingHom)
        (Affine.baseChange (W₁.map σ.toRingHom) F).FunctionField).Point
  | .zero => 0
  | .some x y h => .some (conjFunctionField W₁ σ x) (conjFunctionField W₁ σ y) <| by
      rw [← baseChange_map_conjFunctionField]
      exact (Affine.map_nonsingular _ (conjFunctionField W₁ σ).injective x y).mpr h

/-- **The conjugate of an isogeny by a field automorphism.** Let `φ : W₁ → W₂` be an isogeny of
elliptic curves over a field `F`, encoded by a point of `W₂` over `F(W₁)`, and let `σ` be a ring
automorphism of `F`. Applying `σ` to the coefficients of the rational map gives an isogeny
`φ^σ : W₁^σ → W₂^σ` between the conjugate curves `Wᵢ^σ = Wᵢ.map σ`: its point is
`conjPoint W₁ W₂ σ φ.point`, the zero isogeny goes to the zero isogeny, and the pole of the
`x`-coordinate at the origin is preserved (`valuationAtInfinity_conjFunctionField`).

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare,
Fall 2025, Lecture 20, proof of Theorem 20.12, p. 6 ("σ acts on isogenies via its action on the
coefficients of the rational map defining the isogeny"), stated there for `σ ∈ Gal(Q̄/Q)`. -/
def conj (φ : Isogeny W₁ W₂) (σ : F ≃+* F) : Isogeny (W₁.map σ.toRingHom) (W₂.map σ.toRingHom) :=
  ⟨conjPoint W₁ W₂ σ φ.point, by
    obtain ⟨P, hP⟩ := φ
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      refine Or.inr ?_
      rcases hP with hP | hP
      · exact absurd hP (by simp)
      · exact lt_of_lt_of_eq hP (valuationAtInfinity_conjFunctionField W₁ σ x).symm⟩

@[simp]
theorem conj_zero (σ : F ≃+* F) : (0 : Isogeny W₁ W₂).conj σ = 0 := rfl

theorem conj_point (φ : Isogeny W₁ W₂) (σ : F ≃+* F) :
    (φ.conj σ).point = conjPoint W₁ W₂ σ φ.point := rfl

end Isogeny

end WeierstrassCurve
