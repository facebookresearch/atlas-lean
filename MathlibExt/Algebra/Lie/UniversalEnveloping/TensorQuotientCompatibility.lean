/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.TensorQuotient
public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientNaturality
public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorModuleAction

/-!
# Enveloping tensor quotient compatibility and equivariant bilinear descent

The native quotient tensor equivalence is linear for the actual extended enveloping actions.
The tensor quotient projection intertwines the coproduct representations. An equivariant
bilinear coefficient map descends through both quotients when it vanishes on S times N and
M times T. The relation-kernel proof uses the two actual inclusion ranges; descent and its
uniqueness are derived from the native quotient universal property.
-/

@[expose] public section
noncomputable section

universe u v w w' w''

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The native coproduct tensor module identifies with the actual enveloping quotient module. -/
def envelopingQuotientTensorEquiv (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := LieModule.universalEnvelopingModule R L ((M ⊗[R] N) ⧸ quotientRelations S T)
    ((M ⧸ S) ⊗[R] (N ⧸ T)) ≃ₗ[UniversalEnvelopingAlgebra R L]
      (M ⊗[R] N) ⧸ quotientRelations S T := by
  letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
    (LieModule.universalEnvelopingAction R L (N ⧸ T))
  letI := LieModule.universalEnvelopingModule R L ((M ⊗[R] N) ⧸ quotientRelations S T)
  let e := quotientTensorEquiv S T
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro a q
        change e (Bialgebra.tensorRepresentation
          (LieModule.universalEnvelopingAction R L (M ⧸ S))
          (LieModule.universalEnvelopingAction R L (N ⧸ T)) a q) =
            LieModule.universalEnvelopingAction R L
              ((M ⊗[R] N) ⧸ quotientRelations S T) a (e q)
        rw [LieModule.tensorAction_eq R L]
        exact LieModuleHom.universalEnvelopingAction_map e.toLieModuleHom a q }

/-- Enveloping quotient comparison keeps each actual pure coefficient class. -/
theorem envelopingQuotientTensorEquiv_tmul_mk
    (S : LieSubmodule R L M) (T : LieSubmodule R L N) (m : M) (n : N) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := LieModule.universalEnvelopingModule R L ((M ⊗[R] N) ⧸ quotientRelations S T)
    envelopingQuotientTensorEquiv S T
        (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) =
      LieSubmodule.Quotient.mk' (quotientRelations S T) (m ⊗ₜ[R] n) := by
  change quotientTensorEquiv S T
    (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) = _
  exact quotientTensorEquiv_tmul_mk S T m n

/-- The tensor quotient projection preserves every actual coproduct enveloping operator. -/
theorem quotientProjection_coproduct_action (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (a : UniversalEnvelopingAlgebra R L) (q : M ⊗[R] N) :
    quotientProjection S T
        (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L M)
          (LieModule.universalEnvelopingAction R L N) a q) =
      Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
        (LieModule.universalEnvelopingAction R L (N ⧸ T)) a (quotientProjection S T q) := by
  rw [LieModule.tensorAction_eq R L, LieModule.tensorAction_eq R L]
  exact LieModuleHom.universalEnvelopingAction_map (quotientProjection S T) a q

section BilinearDescent

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Raw vanishing on the two factor submodules kills the actual tensor relation submodule. -/
theorem quotientRelations_le_bilinear_ker (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0) :
    quotientRelations S T ≤ (TensorProduct.LieModule.liftLie R L M N P f).ker := by
  change (map S.incl (LieModuleHom.id : N →ₗ⁅R,L⁆ N)).range ⊔
    (map (LieModuleHom.id : M →ₗ⁅R,L⁆ M) T.incl).range ≤ _
  apply sup_le
  · intro q hq
    obtain ⟨u, rfl⟩ := hq
    change TensorProduct.LieModule.liftLie R L M N P f
      (map S.incl (LieModuleHom.id : N →ₗ⁅R,L⁆ N) u) = 0
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n =>
      rw [map_tmul, TensorProduct.LieModule.liftLie_apply]
      exact hS m m.property n
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  · intro q hq
    obtain ⟨u, rfl⟩ := hq
    change TensorProduct.LieModule.liftLie R L M N P f
      (map (LieModuleHom.id : M →ₗ⁅R,L⁆ M) T.incl u) = 0
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n =>
      rw [map_tmul, TensorProduct.LieModule.liftLie_apply]
      exact hT m n n.property
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

/-- An actual equivariant bilinear map descends through the two native coefficient quotients. -/
def bilinearQuotientDesc (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0) :
    (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P :=
  (LieSubmodule.liftQ (quotientRelations S T)
    (TensorProduct.LieModule.liftLie R L M N P f)
      (quotientRelations_le_bilinear_ker S T f hS hT)).comp
        (quotientTensorEquiv S T).toLieModuleHom

/-- Two-factor descent retains the original bilinear coefficient value on representatives. -/
theorem bilinearQuotientDesc_tmul_mk (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0)
    (m : M) (n : N) :
    bilinearQuotientDesc S T f hS hT
        (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) = f m n := by
  change LieSubmodule.liftQ (quotientRelations S T)
    (TensorProduct.LieModule.liftLie R L M N P f)
      (quotientRelations_le_bilinear_ker S T f hS hT)
        (quotientTensorEquiv S T
          (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n)) = _
  rw [quotientTensorEquiv_tmul_mk, LieSubmodule.liftQ_mk,
    TensorProduct.LieModule.liftLie_apply]

/-- Descent composed with the actual tensor quotient projection recovers the original map. -/
theorem bilinearQuotientDesc_comp_projection (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0) :
    (bilinearQuotientDesc S T f hS hT).comp (quotientProjection S T) =
      TensorProduct.LieModule.liftLie R L M N P f := by
  apply LieModuleHom.ext
  intro q
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    rw [LieModuleHom.comp_apply, quotientProjection_tmul, bilinearQuotientDesc_tmul_mk,
      TensorProduct.LieModule.liftLie_apply]
  | add q r hq hr => rw [map_add, map_add, hq, hr]

/-- The original bilinear values determine the descended map uniquely on actual quotients. -/
theorem bilinearQuotientDesc_unique (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0)
    (g : (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P)
    (hg : ∀ m n, g (LieSubmodule.Quotient.mk' S m ⊗ₜ[R]
      LieSubmodule.Quotient.mk' T n) = f m n) : g = bilinearQuotientDesc S T f hS hT := by
  apply LieModuleHom.ext
  intro q
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    rw [bilinearQuotientDesc_tmul_mk]
    exact hg m n
  | add q r hq hr => rw [map_add, map_add, hq, hr]

/-- A map on the two quotients pulls back to its actual equivariant bilinear coefficient map. -/
def bilinearQuotientPullback (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (g : (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P) : M →ₗ⁅R,L⁆ N →ₗ[R] P :=
  (TensorProduct.LieModule.liftLie R L M N P).symm (g.comp (quotientProjection S T))

/-- Pullback is evaluation on the two actual represented quotient coefficients. -/
theorem bilinearQuotientPullback_apply (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (g : (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P) (m : M) (n : N) :
    bilinearQuotientPullback S T g m n =
      g (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) := by
  have h := LieModuleHom.congr_fun
    ((TensorProduct.LieModule.liftLie R L M N P).apply_symm_apply
      (g.comp (quotientProjection S T))) (m ⊗ₜ[R] n)
  rw [TensorProduct.LieModule.liftLie_apply] at h
  exact h

/-- Pullback kills the two original submodule factors through their native quotient projections. -/
theorem bilinearQuotientPullback_vanishes
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (g : (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P) :
    (∀ m ∈ S, ∀ n, bilinearQuotientPullback S T g m n = 0) ∧
      (∀ m, ∀ n ∈ T, bilinearQuotientPullback S T g m n = 0) := by
  constructor
  · intro m hm n
    rw [bilinearQuotientPullback_apply, (LieSubmodule.Quotient.mk_eq_zero S).mpr hm,
      TensorProduct.zero_tmul, map_zero]
  · intro m n hn
    rw [bilinearQuotientPullback_apply, (LieSubmodule.Quotient.mk_eq_zero T).mpr hn,
      TensorProduct.tmul_zero, map_zero]

/-- Maps on quotient tensors correspond to equivariant bilinear maps vanishing on both
factor submodules. -/
def bilinearQuotientHomEquiv (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    ((M ⧸ S) ⊗[R] (N ⧸ T) →ₗ⁅R,L⁆ P) ≃
      {f : M →ₗ⁅R,L⁆ N →ₗ[R] P //
        (∀ m ∈ S, ∀ n, f m n = 0) ∧ (∀ m, ∀ n ∈ T, f m n = 0)} where
  toFun g := ⟨bilinearQuotientPullback S T g, bilinearQuotientPullback_vanishes S T g⟩
  invFun f := bilinearQuotientDesc S T f.val f.property.1 f.property.2
  left_inv g := by
    apply LieModuleHom.ext
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul qm qn =>
      obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
      obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
      rw [bilinearQuotientDesc_tmul_mk, bilinearQuotientPullback_apply]
    | add q r hq hr => rw [map_add, map_add, hq, hr]
  right_inv f := by
    apply Subtype.ext
    apply LieModuleHom.ext
    intro m
    apply LinearMap.ext
    intro n
    rw [bilinearQuotientPullback_apply, bilinearQuotientDesc_tmul_mk]

/-- The actual coproduct operators commute with two-factor descent to the target coefficients. -/
theorem bilinearQuotientDesc_coproduct_action (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N →ₗ[R] P)
    (hS : ∀ m ∈ S, ∀ n, f m n = 0) (hT : ∀ m, ∀ n ∈ T, f m n = 0)
    (a : UniversalEnvelopingAlgebra R L) (q : (M ⧸ S) ⊗[R] (N ⧸ T)) :
    bilinearQuotientDesc S T f hS hT
        (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
          (LieModule.universalEnvelopingAction R L (N ⧸ T)) a q) =
      LieModule.universalEnvelopingAction R L P a (bilinearQuotientDesc S T f hS hT q) := by
  rw [LieModule.tensorAction_eq R L]
  exact LieModuleHom.universalEnvelopingAction_map (bilinearQuotientDesc S T f hS hT) a q

end BilinearDescent

end TensorProduct.LieModule
