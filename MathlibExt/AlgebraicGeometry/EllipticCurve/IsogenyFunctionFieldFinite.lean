/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyComp
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LocalRingAtInfinity

/-!
# The function field extension of an isogeny

For a nonzero isogeny `φ : W₁ → W₂`, the function field `F(W₁)` is finite-dimensional over the
image of the pullback `φ^*` (`WeierstrassCurve.Isogeny.finiteDimensional_fieldRange_pullback`).
Along the way: a function with a pole at the origin is transcendental over `F`
(`WeierstrassCurve.Isogeny.transcendental_of_one_lt_valuationAtInfinity`), and the function field
of an elliptic curve has transcendence degree at most `1`.

## References

* J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2020, Chapter II, Proposition 1.5.
-/

@[expose] public section

universe u

namespace WeierstrassCurve

variable {F : Type u} [Field F]

namespace Isogeny

open Polynomial IntermediateField

/-- Nonzero constants have valuation `1` at infinity. -/
private theorem valuationAtInfinity_algebraMap_eq_one (W : WeierstrassCurve F) {c : F}
    (hc : c ≠ 0) :
    W.valuationAtInfinity (algebraMap F (Affine.baseChange W F).FunctionField c) = 1 := by
  change W.valuationAtInfinity (algebraMap F W.toAffine.FunctionField c) = 1
  rw [IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing]
  exact W.valuationAtInfinity_algebraMap_constant hc

/-- A function with a pole at the origin is transcendental over the constants. -/
theorem transcendental_of_one_lt_valuationAtInfinity (W : WeierstrassCurve F)
    {f : (Affine.baseChange W F).FunctionField} (h : 1 < W.valuationAtInfinity f) :
    Transcendental F f := by
  rintro ⟨p, hp, hpf⟩
  have hf0 : W.valuationAtInfinity f ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, W.valuationAtInfinity f = WithZero.exp k :=
    ⟨WithZero.log _, (WithZero.exp_log hf0).symm⟩
  have hk0 : 0 < k := by
    rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact h
  have hv := valuation_map_polynomial W.valuationAtInfinity (aeval f).toRingHom
    (fun c hc => by
      change W.valuationAtInfinity (aeval f (C c)) = 1
      rw [aeval_C]
      exact valuationAtInfinity_algebraMap_eq_one W hc)
    (by change W.valuationAtInfinity (aeval f X) = _; rw [aeval_X]; exact hk) hk0 hp
  change W.valuationAtInfinity (aeval f p) = _ at hv
  exact WithZero.exp_ne_zero (hv.symm.trans ((Valuation.zero_iff _).mpr hpf))


/-- The generic `y` is integral over `F(x)`, by the Weierstrass equation. -/
private theorem isIntegral_genericY (W : WeierstrassCurve F) [W.IsElliptic] :
    _root_.IsIntegral F⟮Affine.genericX W F⟯ (Affine.genericY W F) := by
  set x := Affine.genericX W F
  set y := Affine.genericY W F
  have hx : ∀ c : F, (algebraMap F (Affine.baseChange W F).FunctionField c) ∈ F⟮x⟯ :=
    fun c => IntermediateField.algebraMap_mem _ c
  have hxm : x ∈ F⟮x⟯ := IntermediateField.mem_adjoin_simple_self F x
  let b : F⟮x⟯ := ⟨algebraMap F _ W.a₁ * x + algebraMap F _ W.a₃,
    add_mem (mul_mem (hx _) hxm) (hx _)⟩
  let c : F⟮x⟯ := ⟨-(x ^ 3 + algebraMap F _ W.a₂ * x ^ 2 + algebraMap F _ W.a₄ * x +
    algebraMap F _ W.a₆), neg_mem (add_mem (add_mem (add_mem (pow_mem hxm 3)
      (mul_mem (hx _) (pow_mem hxm 2))) (mul_mem (hx _) hxm)) (hx _))⟩
  refine ⟨X ^ 2 + C b * X + C c, by monicity!, ?_⟩
  have heq := Affine.generic_equation W F
  rw [Affine.equation_iff] at heq
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, b, c]
  change y ^ 2 + (algebraMap F _ W.a₁ * x + algebraMap F _ W.a₃) * y +
    -(x ^ 3 + algebraMap F _ W.a₂ * x ^ 2 + algebraMap F _ W.a₄ * x + algebraMap F _ W.a₆) = 0
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆] at heq
  linear_combination heq

/-- The function field of an elliptic curve is algebraic over `F(x)`. -/
private theorem isAlgebraic_adjoin_genericX (W : WeierstrassCurve F) [W.IsElliptic] :
    Algebra.IsAlgebraic F⟮Affine.genericX W F⟯ (Affine.baseChange W F).FunctionField := by
  set x := Affine.genericX W F
  set y := Affine.genericY W F
  have htop : F⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact Affine.FunctionField.adjoin_X_Y_eq_top (Affine.baseChange W F)
  have hfin : FiniteDimensional F⟮x⟯ F⟮x⟯⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_genericY W)
  rw [htop] at hfin
  have : FiniteDimensional F⟮x⟯ (Affine.baseChange W F).FunctionField :=
    (IntermediateField.topEquiv (F := F⟮x⟯)).toLinearEquiv.finiteDimensional
  infer_instance

/-- The function field of an elliptic curve has transcendence degree at most `1`. -/
private theorem trdeg_le_one (W : WeierstrassCurve F) [W.IsElliptic] :
    Algebra.trdeg F (Affine.baseChange W F).FunctionField ≤
      Cardinal.mk PUnit.{u + 1} := by
  set x := Affine.genericX W F
  have hx : Transcendental F x := by
    have h1 := one_lt_valuationAtInfinity_xc (id_ne_zero W)
    rw [id_point, Affine.genericPoint, Affine.Point.xc_some] at h1
    exact transcendental_of_one_lt_valuationAtInfinity W h1
  have hb : IsTranscendenceBasis F (fun _ : PUnit.{u + 1} => x) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ⟨fun z => ?_⟩⟩
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff]
    have := isAlgebraic_adjoin_genericX W
    exact Algebra.IsAlgebraic.isAlgebraic z
  exact (hb.cardinalMk_eq_trdeg).symm.le

/-- A function with a pole at the origin generates a subfield over which the function field is
algebraic. -/
private theorem isAlgebraic_adjoin_of_one_lt (W : WeierstrassCurve F) [W.IsElliptic]
    {t : (Affine.baseChange W F).FunctionField} (ht : 1 < W.valuationAtInfinity t) :
    Algebra.IsAlgebraic F⟮t⟯ (Affine.baseChange W F).FunctionField := by
  have hi : AlgebraicIndependent F (fun _ : PUnit.{u + 1} => t) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_of_one_lt_valuationAtInfinity W ht)
  have hb : IsTranscendenceBasis F (fun _ : PUnit.{u + 1} => t) :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (trdeg_le_one W)
  refine ⟨fun z => ?_⟩
  have := hb.isAlgebraic
  rw [Set.range_const] at this
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr (Algebra.IsAlgebraic.isAlgebraic z)

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The function field extension of an isogeny is finite.** For a nonzero isogeny
`φ : W₁ → W₂` of elliptic curves over a field `F`, the function field `F(W₁)` is finite-dimensional
over the image of the pullback `φ^* : F(W₂) → F(W₁)`. The function `x ∘ φ` has a pole at the origin,
so it is transcendental over `F`; as `F(W₁)` has transcendence degree `1` (it is algebraic over
`F(x)`), `F(W₁)` is algebraic over `F(x ∘ φ)`, and it is generated by `x` and `y`.

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2020, Chapter II, proof of
Proposition 1.5, p. 49, whose proof uses the norm from `k(E)` to `φ^* k(E′)`; the finiteness is
worked out here. -/
theorem finiteDimensional_fieldRange_pullback {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) :
    FiniteDimensional (φ.pullback hφ).fieldRange (Affine.baseChange W₁ F).FunctionField := by
  set M := (φ.pullback hφ).fieldRange
  set t := φ.point.xc
  have htM : F⟮t⟯ ≤ M := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨Affine.genericX W₂ F, pullback_genericX φ hφ⟩
  have halg := isAlgebraic_adjoin_of_one_lt W₁ (one_lt_valuationAtInfinity_xc hφ)
  let _ : Algebra F⟮t⟯ M := (IntermediateField.inclusion htM).toAlgebra
  have : IsScalarTower F⟮t⟯ M (Affine.baseChange W₁ F).FunctionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : ∀ z : (Affine.baseChange W₁ F).FunctionField, _root_.IsIntegral M z :=
    fun z => ((Algebra.IsAlgebraic.isAlgebraic (R := F⟮t⟯) z).isIntegral).tower_top
  have htop : M⟮Affine.genericX W₁ F, Affine.genericY W₁ F⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.restrictScalars_top, eq_top_iff,
      ← Affine.FunctionField.adjoin_X_Y_eq_top (Affine.baseChange W₁ F)]
    exact IntermediateField.adjoin_le_iff.mpr (fun z hz =>
      IntermediateField.subset_adjoin M _ hz)
  have hfin : FiniteDimensional M M⟮Affine.genericX W₁ F, Affine.genericY W₁ F⟯ :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => hint z)
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := M)).toLinearEquiv.finiteDimensional

end Isogeny

end WeierstrassCurve
