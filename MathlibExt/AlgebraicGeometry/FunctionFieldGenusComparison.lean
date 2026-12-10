/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FunctionFieldGenus
public import MathlibExt.AlgebraicGeometry.Curve.AdelicIndex
public import MathlibExt.RingTheory.Valuation.FunctionFieldPID

/-!
# Comparing the two adelic presentations of the genus

Both dimensions use the given base field `K`, not necessarily the full field of constants.
In one presentation a place is a proper valuation subalgebra; in the other it also carries
principality of the valuation ring. For a one-variable function field, principality follows
from finiteness over `K(t)`. Changing the index of an adele along this equivalence preserves
integrality at each coordinate and sends diagonal families to diagonal families.
-/

@[expose] public noncomputable section

namespace AlgebraicCurve

open MathlibExt.AlgebraicGeometry.FaltingsWanted.AlgebraicGeometry.Faltings

local notation "ValPlace" =>
  MathlibExt.AlgebraicGeometry.FaltingsWanted.AlgebraicGeometry.Faltings.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [BundledFunctionField K F]

/-- **Places over the chosen field.** For a finite extension `F/K(t)`, send a proper valuation
`K`-subalgebra to the curve place with the same valuation ring, and conversely forget the proof
of principality. Both maps use the given `K`.

Source: derived here. -/
def curvePlaceEquiv : ValPlace K F ≃ AlgebraicCurve.Place K F where
  toFun v := by
    let x := algebraMap (RatFunc K) F RatFunc.X
    letI : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F :=
      FunctionField.FiniteDimensional.adjoin_algebraMap_X
    have hn : v.toValuationSubring ≠ ⊤ := fun he ↦ v.ne_top <| by
      apply SetLike.coe_injective
      exact congrArg (fun O : ValuationSubring F ↦ (O : Set F)) he
    exact ⟨v.toValuationSubring, v.algebraMap_mem, hn,
      ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin x _ v.algebraMap_mem hn⟩
  invFun v :=
    { toSubalgebra := { v.toValuationSubring.toSubring with algebraMap_mem' := v.algebraMap_mem' }
      neg_mem' := v.toValuationSubring.neg_mem'
      mem_or_inv_mem' := v.toValuationSubring.mem_or_inv_mem'
      ne_top := fun he ↦ v.ne_top' <| SetLike.coe_injective <|
        congrArg (fun O : Subalgebra K F ↦ (O : Set F)) he }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Valuation ring of a reindexed place.** For a finite extension `F/K(t)` and a valuation
place `v`, `(curvePlaceEquiv v).toValuationSubring = v.toValuationSubring`.

Source: derived here. -/
@[simp] theorem curvePlaceEquiv_toValuationSubring (v : ValPlace K F) :
    (curvePlaceEquiv v).toValuationSubring = v.toValuationSubring := rfl

/-- **Valuation ring of an inversely reindexed place.** For a finite extension `F/K(t)` and a
curve place `w`, `(curvePlaceEquiv.symm w).toValuationSubring = w.toValuationSubring`.

Source: derived here. -/
@[simp] theorem curvePlaceEquiv_symm_toValuationSubring (w : AlgebraicCurve.Place K F) :
    (curvePlaceEquiv.symm w).toValuationSubring = w.toValuationSubring := rfl

omit [BundledFunctionField K F] in
private lemma adic_le_one_iff_mem (v : AlgebraicCurve.Place K F) (x : F) :
    v.adicValuation x ≤ 1 ↔ x ∈ v.toValuationSubring := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [v.adicValuation_le_one_iff, or_iff_right hx, v.mem_iff_ord_nonneg hx]

/-- **Adelic reindexing over the chosen field.** For a finite extension `F/K(t)`, this
`K`-linear equivalence sends a restricted-product adele `a` to the family
`w ↦ a (curvePlaceEquiv.symm w)` on curve places. Its inverse sends `b` to
`v ↦ b (curvePlaceEquiv v)`.

Source: derived here. -/
def curveAdeleEquiv : Adele K F ≃ₗ[K] AlgebraicCurve.adeleSpace K F where
  toFun a := ⟨fun v ↦ a (curvePlaceEquiv.symm v), by
    apply AlgebraicCurve.mem_adeleSpace_iff_finite.mpr
    have h := (Filter.eventually_cofinite.mp a.2).preimage
      (curvePlaceEquiv (K := K) (F := F)).symm.injective.injOn
    apply h.subset
    intro v hv hm
    exact hv ((adic_le_one_iff_mem v _).2 hm)⟩
  invFun a := ⟨fun v ↦ a.val (curvePlaceEquiv v), by
    apply Filter.eventually_cofinite.mpr
    have h := (AlgebraicCurve.mem_adeleSpace_iff_finite.mp a.2).preimage
      (curvePlaceEquiv (K := K) (F := F)).injective.injOn
    apply h.subset
    intro v hv hl
    exact hv ((adic_le_one_iff_mem (curvePlaceEquiv v) _).1 hl)⟩
  left_inv a := rfl
  right_inv a := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Coordinate of a reindexed adele.** For a finite extension `F/K(t)`, an adele `a`
and a curve place `w`, the `w`-coordinate of `curveAdeleEquiv a` is `a (curvePlaceEquiv.symm w)`.

Source: derived here. -/
@[simp] theorem coe_curveAdeleEquiv_apply (a : Adele K F) (w : AlgebraicCurve.Place K F) :
    (curveAdeleEquiv a : AlgebraicCurve.Place K F → F) w = a (curvePlaceEquiv.symm w) := rfl

/-- **Coordinate of an inversely reindexed adele.** For a finite extension `F/K(t)`, a curve
adele `a` and a valuation place `v`, the `v`-coordinate of `curveAdeleEquiv.symm a` equals the
`curvePlaceEquiv v`-coordinate of `a`.

Source: derived here. -/
@[simp] theorem curveAdeleEquiv_symm_apply (a : adeleSpace K F) (v : ValPlace K F) :
    (curveAdeleEquiv.symm a) v = (a : AlgebraicCurve.Place K F → F) (curvePlaceEquiv v) := rfl

/-- **Reindexing the integral subspace.** For a finite extension `F/K(t)`, the image of
`integralAdele K F` under `curveAdeleEquiv` is the inverse image of `adeleBdd 0` under the
inclusion of `adeleSpace K F` into all families on curve places.

Source: derived here. -/
lemma map_integralAdele_curveAdeleEquiv : (integralAdele K F).map curveAdeleEquiv.toLinearMap =
    (AlgebraicCurve.adeleBdd (0 : AlgebraicCurve.Divisor K F)).comap
      (AlgebraicCurve.adeleSpace K F).subtype := by
  ext a
  rw [Submodule.mem_map_equiv, mem_integralAdele, Submodule.mem_comap, mem_adeleBdd,
    Submodule.coe_subtype]
  simp only [curveAdeleEquiv_symm_apply, Finsupp.zero_apply, WithZero.exp_zero, adic_le_one_iff_mem]
  constructor
  · intro h w
    have hw : a.val (curvePlaceEquiv (curvePlaceEquiv.symm w)) ∈
        (curvePlaceEquiv.symm w).toValuationSubring := h (curvePlaceEquiv.symm w)
    simpa only [Equiv.apply_symm_apply, curvePlaceEquiv_symm_toValuationSubring] using hw
  · intro h v
    have hv := h (curvePlaceEquiv v)
    rw [curvePlaceEquiv_toValuationSubring] at hv
    exact hv

/-- **Reindexing the principal subspace.** For a finite extension `F/K(t)`, `curveAdeleEquiv`
sends the range of the `K`-linear map `F → Adele K F` underlying `IsScalarTower.toAlgHom` onto the
inverse image of the global diagonal `globalSub K F` under the inclusion of `adeleSpace K F`.

Source: derived here. -/
lemma map_range_toAlgHom_curveAdeleEquiv :
    (IsScalarTower.toAlgHom K F (Adele K F)).toLinearMap.range.map curveAdeleEquiv.toLinearMap =
      (AlgebraicCurve.globalSub K F).comap (AlgebraicCurve.adeleSpace K F).subtype := by
  ext a
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, funext fun v ↦ ?_⟩
    have h : (Adele.principal K f) (curvePlaceEquiv.symm v) =
        (curveAdeleEquiv.symm a) (curvePlaceEquiv.symm v) :=
      congrArg (fun z : Adele K F ↦ z (curvePlaceEquiv.symm v)) hf
    rw [diagonalHom_apply]
    simpa only [Adele.principal_apply, curveAdeleEquiv_symm_apply, Equiv.apply_symm_apply] using h
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    ext v
    exact (congrFun hf (curvePlaceEquiv v)).trans (curveAdeleEquiv_symm_apply a v).symm

/-- **Genus as the index at the zero divisor.** For a finite extension `F/K(t)`,
`genus K F = indexOfSpecialty (0 : Divisor K F)`. Both quotient dimensions are taken over `K`;
there is no full-constant-field hypothesis.

Source: derived here. -/
theorem genus_eq_indexOfSpecialty :
    genus K F = AlgebraicCurve.indexOfSpecialty (0 : AlgebraicCurve.Divisor K F) := by
  apply LinearEquiv.finrank_eq
  apply Submodule.Quotient.equiv _ _ curveAdeleEquiv
  rw [Submodule.map_sup, map_integralAdele_curveAdeleEquiv, map_range_toAlgHom_curveAdeleEquiv]

end AlgebraicCurve
