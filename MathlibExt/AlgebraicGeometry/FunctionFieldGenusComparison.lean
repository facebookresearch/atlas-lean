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

/-- Identify the proper valuation subalgebras of the function field with the discrete places
of the algebraic-curve presentation, without extending the base field. -/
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

omit [BundledFunctionField K F] in
private lemma adic_le_one_iff_mem (v : AlgebraicCurve.Place K F) (x : F) :
    v.adicValuation x ≤ 1 ↔ x ∈ v.toValuationSubring := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [v.adicValuation_le_one_iff, or_iff_right hx, v.mem_iff_ord_nonneg hx]

/-- Reindex the restricted-product adeles as families on curve places. The finite set of poles
is transported by the same equivalence as the coordinates. -/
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
  left_inv a := by ext v; change a (curvePlaceEquiv.symm (curvePlaceEquiv v)) = a v; simp
  right_inv a := by ext v; change a.val (curvePlaceEquiv (curvePlaceEquiv.symm v)) = a.val v; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing identifies the integral adeles with the bounded adeles of the zero divisor. -/
lemma map_integralAdele : (integralAdele K F).map curveAdeleEquiv.toLinearMap =
    (AlgebraicCurve.adeleBdd (0 : AlgebraicCurve.Divisor K F)).comap
      (AlgebraicCurve.adeleSpace K F).subtype := by
  ext a
  rw [Submodule.mem_map_equiv]
  change (∀ v : ValPlace K F, a.val (curvePlaceEquiv v) ∈ v) ↔
    ∀ v : AlgebraicCurve.Place K F, v.adicValuation (a.val v) ≤ WithZero.exp (0 : ℤ)
  simp only [WithZero.exp_zero, adic_le_one_iff_mem]
  constructor
  · intro h v
    have hv := h (curvePlaceEquiv.symm v)
    rw [Equiv.apply_symm_apply] at hv
    exact hv
  · exact fun h v ↦ h (curvePlaceEquiv v)

/-- The principal adelic subspace maps onto precisely the global diagonal families. -/
lemma map_principalAdele :
    (IsScalarTower.toAlgHom K F (Adele K F)).toLinearMap.range.map curveAdeleEquiv.toLinearMap =
      (AlgebraicCurve.globalSub K F).comap (AlgebraicCurve.adeleSpace K F).subtype := by
  ext a
  rw [Submodule.mem_map_equiv]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, funext fun v ↦ ?_⟩
    have h := congrArg (fun z : Adele K F ↦ z (curvePlaceEquiv.symm v)) hf
    change f = a.val (curvePlaceEquiv (curvePlaceEquiv.symm v)) at h
    simpa using h
  · rintro ⟨f, hf⟩
    exact ⟨f, by ext v; exact congrFun hf (curvePlaceEquiv v)⟩

/-- The LeanEval adelic genus equals the index of specialty of the zero divisor when both use
the same base field `K`: reindexing identifies the integral and principal subspaces and hence
the quotients. No assumption that `K` is the full constant field is needed for this comparison. -/
theorem genus_eq_indexOfSpecialty :
    genus K F = AlgebraicCurve.indexOfSpecialty (0 : AlgebraicCurve.Divisor K F) := by
  apply LinearEquiv.finrank_eq
  apply Submodule.Quotient.equiv _ _ curveAdeleEquiv
  rw [Submodule.map_sup, map_integralAdele, map_principalAdele]

end AlgebraicCurve
