/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.TensorQuotientLieMap
public import MathlibExt.Algebra.Lie.QuotientRestriction
public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientNaturality
public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorQuotientCompatibility

/-!
# Tensor quotient compatibility through a changed Lie algebra

Original factor intertwiners along a Lie homomorphism give a tensor map into the native
pulled-back coefficient action. The actual tensor quotient relations are preserved by the
ground-linear maps. Enveloping quotient maps therefore act through the induced U(f), and
the coefficient bilinear map pulls back and descends through the same actual quotients.
All relation and vanishing conditions are derived from the original factor maps.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w'' w3 w4

open scoped TensorProduct

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L' P] [LieModule R L' P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L' Q] [LieModule R L' Q]

/-- The original intertwiners give an actual tensor Lie map into the native pulled-back action. -/
def tensorCoefficientLieMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆) :
    letI := LieRingModule.compLieHom (P ⊗[R] Q) f
    letI := LieModule.compLieHom (P ⊗[R] Q) f
    M ⊗[R] N →ₗ⁅R,L⁆ P ⊗[R] Q := by
  letI := LieRingModule.compLieHom (P ⊗[R] Q) f
  letI := LieModule.compLieHom (P ⊗[R] Q) f
  exact
    { TensorProduct.map g h with
      map_lie' := by
        intro x t
        have H := LieModule.tensorAction_lieMap_naturality R L f g h hg hh
          (UniversalEnvelopingAlgebra.ι R x) t
        rw [LieModule.tensorAction_eq R L, LieModule.tensorAction_eq R L',
          UniversalEnvelopingAlgebra.map_ι, LieModule.universalEnvelopingAction_ι,
          LieModule.universalEnvelopingAction_ι] at H
        exact H }

/-- The actual tensor map retains both original coefficient values. -/
theorem tensorCoefficientLieMap_tmul (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (m : M) (n : N) :
    letI := LieRingModule.compLieHom (P ⊗[R] Q) f
    letI := LieModule.compLieHom (P ⊗[R] Q) f
    tensorCoefficientLieMap f g h hg hh (m ⊗ₜ[R] n) = g m ⊗ₜ[R] h n := rfl

/-- The quotient factor tensor map intertwines all coproduct operators through U(f). -/
theorem tensorQuotientMap_coproduct_intertwines (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h)
    (a : UniversalEnvelopingAlgebra R L) (t : (M ⧸ S) ⊗[R] (N ⧸ T)) :
    let gQ : M ⧸ S →ₗ[R] P ⧸ S' := Submodule.mapQ S.toSubmodule S'.toSubmodule g hS
    let hQ : N ⧸ T →ₗ[R] Q ⧸ T' := Submodule.mapQ T.toSubmodule T'.toSubmodule h hT
    TensorProduct.map gQ hQ
        (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
          (LieModule.universalEnvelopingAction R L (N ⧸ T)) a t) =
      Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L' (P ⧸ S'))
        (LieModule.universalEnvelopingAction R L' (Q ⧸ T')) (UniversalEnvelopingAlgebra.map R f a)
          (TensorProduct.map gQ hQ t) := by
  let gQ : M ⧸ S →ₗ[R] P ⧸ S' := Submodule.mapQ S.toSubmodule S'.toSubmodule g hS
  let hQ : N ⧸ T →ₗ[R] Q ⧸ T' := Submodule.mapQ T.toSubmodule T'.toSubmodule h hT
  have hgQ (x : L) (m : M ⧸ S) : gQ ⁅x, m⁆ = ⁅f x, gQ m⁆ := by
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S m
    change LieSubmodule.Quotient.mk' S' (g ⁅x, m⁆) =
      LieSubmodule.Quotient.mk' S' ⁅f x, g m⁆
    exact congrArg (LieSubmodule.Quotient.mk' S') (hg x m)
  have hhQ (x : L) (n : N ⧸ T) : hQ ⁅x, n⁆ = ⁅f x, hQ n⁆ := by
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T n
    change LieSubmodule.Quotient.mk' T' (h ⁅x, n⁆) =
      LieSubmodule.Quotient.mk' T' ⁅f x, h n⁆
    exact congrArg (LieSubmodule.Quotient.mk' T') (hh x n)
  exact LieModule.tensorAction_lieMap_naturality R L f gQ hQ hgQ hhQ a t

/-- The actual quotient tensor coefficient map is linear for native U(f) scalar restriction. -/
def restrictedTensorQuotientMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L' (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L' (Q ⧸ T'))
    letI : Module (UniversalEnvelopingAlgebra R L) ((P ⧸ S') ⊗[R] (Q ⧸ T')) :=
      Module.compHom ((P ⧸ S') ⊗[R] (Q ⧸ T')) (UniversalEnvelopingAlgebra.map R f).toRingHom
    (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ[UniversalEnvelopingAlgebra R L]
      (P ⧸ S') ⊗[R] (Q ⧸ T') := by
  letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
    (LieModule.universalEnvelopingAction R L (N ⧸ T))
  letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L' (P ⧸ S'))
    (LieModule.universalEnvelopingAction R L' (Q ⧸ T'))
  letI : Module (UniversalEnvelopingAlgebra R L) ((P ⧸ S') ⊗[R] (Q ⧸ T')) :=
    Module.compHom ((P ⧸ S') ⊗[R] (Q ⧸ T')) (UniversalEnvelopingAlgebra.map R f).toRingHom
  let gQ : M ⧸ S →ₗ[R] P ⧸ S' := Submodule.mapQ S.toSubmodule S'.toSubmodule g hS
  let hQ : N ⧸ T →ₗ[R] Q ⧸ T' := Submodule.mapQ T.toSubmodule T'.toSubmodule h hT
  exact
    { toFun := TensorProduct.map gQ hQ
      map_add' := (TensorProduct.map gQ hQ).map_add
      map_smul' := by
        intro a t
        change TensorProduct.map gQ hQ
          (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
            (LieModule.universalEnvelopingAction R L (N ⧸ T)) a t) = _
        exact tensorQuotientMap_coproduct_intertwines f g h hg hh S T S' T' hS hT a t }

/-- The original tensor factor intertwiners descend to the actual relation quotients
through U(f). -/
def restrictedTensorRelationMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    letI := LieModule.universalEnvelopingModule R L
      ((M ⊗[R] N) ⧸ TensorProduct.LieModule.quotientRelations S T)
    letI := LieModule.universalEnvelopingModule R L'
      ((P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T')
    letI : Module (UniversalEnvelopingAlgebra R L)
        ((P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T') :=
      Module.compHom ((P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T')
        (UniversalEnvelopingAlgebra.map R f).toRingHom
    ((M ⊗[R] N) ⧸ TensorProduct.LieModule.quotientRelations S T) →ₗ[UniversalEnvelopingAlgebra R L]
      (P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T' := by
  letI := LieRingModule.compLieHom (P ⊗[R] Q) f
  letI := LieModule.compLieHom (P ⊗[R] Q) f
  have ht (x : L) (t : M ⊗[R] N) :
      TensorProduct.map g h ⁅x, t⁆ = ⁅f x, TensorProduct.map g h t⁆ :=
    (tensorCoefficientLieMap f g h hg hh).map_lie x t
  exact restrictedQuotientMap f (TensorProduct.map g h) ht
    (TensorProduct.LieModule.quotientRelations S T)
    (TensorProduct.LieModule.quotientRelations S' T')
    (TensorProduct.LieModule.quotientRelations_le_comap_linear g h S T S' T' hS hT)

/-- The actual enveloping tensor quotient comparisons commute with joint Lie and factor change. -/
theorem restrictedTensorQuotientEquiv_naturality (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L' (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L' (Q ⧸ T'))
    letI := LieModule.universalEnvelopingModule R L
      ((M ⊗[R] N) ⧸ TensorProduct.LieModule.quotientRelations S T)
    letI := LieModule.universalEnvelopingModule R L'
      ((P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T')
    ∀ t : (M ⧸ S) ⊗[R] (N ⧸ T),
      restrictedTensorRelationMap f g h hg hh S T S' T' hS hT
          (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T t) =
        TensorProduct.LieModule.envelopingQuotientTensorEquiv S' T'
          (restrictedTensorQuotientMap f g h hg hh S T S' T' hS hT t) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    change LieSubmodule.Quotient.mk'
      (TensorProduct.LieModule.quotientRelations S' T') (g m ⊗ₜ[R] h n) = _
    rfl
  | add t u ht hu => rw [map_add, map_add, ht, hu]

/-- The inverse actual quotient tensor comparisons satisfy the same changed-Lie square. -/
theorem restrictedTensorQuotientEquiv_symm_naturality (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L' (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L' (Q ⧸ T'))
    letI := LieModule.universalEnvelopingModule R L
      ((M ⊗[R] N) ⧸ TensorProduct.LieModule.quotientRelations S T)
    letI := LieModule.universalEnvelopingModule R L'
      ((P ⊗[R] Q) ⧸ TensorProduct.LieModule.quotientRelations S' T')
    ∀ x : (M ⊗[R] N) ⧸ TensorProduct.LieModule.quotientRelations S T,
      (TensorProduct.LieModule.envelopingQuotientTensorEquiv S' T').symm
          (restrictedTensorRelationMap f g h hg hh S T S' T' hS hT x) =
        restrictedTensorQuotientMap f g h hg hh S T S' T' hS hT
          ((TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).symm x) := by
  intro x
  obtain ⟨t, rfl⟩ := LieSubmodule.Quotient.surjective_mk'
    (TensorProduct.LieModule.quotientRelations S T) x
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    change (TensorProduct.LieModule.quotientTensorEquiv S' T').symm
      (LieSubmodule.Quotient.mk' (TensorProduct.LieModule.quotientRelations S' T')
        (g m ⊗ₜ[R] h n)) = _
    rw [TensorProduct.LieModule.quotientTensorEquiv_symm_mk_tmul]
    rfl
  | add t u ht hu =>
    simp only [map_add] at ht hu ⊢
    rw [ht, hu]

section BilinearPullback

variable {V : Type w4} [AddCommGroup V] [Module R V] [LieRingModule L' V] [LieModule R L' V]

/-- The raw target bilinear map pulls back through the factor intertwiners and the
native Lie action. -/
def bilinearLieMapPullback (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (b : P →ₗ⁅R,L'⁆ Q →ₗ[R] V) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    M →ₗ⁅R,L⁆ N →ₗ[R] V := by
  letI := LieRingModule.compLieHom (P ⊗[R] Q) f
  letI := LieModule.compLieHom (P ⊗[R] Q) f
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  let B := LieModuleHom.restrictLieHom f (TensorProduct.LieModule.liftLie R L' P Q V b)
  exact (TensorProduct.LieModule.liftLie R L M N V).symm
    (B.comp (tensorCoefficientLieMap f g h hg hh))

/-- Lie-map pullback retains the actual original bilinear values in both factor maps. -/
theorem bilinearLieMapPullback_apply (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (b : P →ₗ⁅R,L'⁆ Q →ₗ[R] V) (m : M) (n : N) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    bilinearLieMapPullback f g h hg hh b m n = b (g m) (h n) := by
  letI := LieRingModule.compLieHom (P ⊗[R] Q) f
  letI := LieModule.compLieHom (P ⊗[R] Q) f
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  let B := LieModuleHom.restrictLieHom f (TensorProduct.LieModule.liftLie R L' P Q V b)
  have H := LieModuleHom.congr_fun
    ((TensorProduct.LieModule.liftLie R L M N V).apply_symm_apply
      (B.comp (tensorCoefficientLieMap f g h hg hh))) (m ⊗ₜ[R] n)
  rw [TensorProduct.LieModule.liftLie_apply] at H
  change bilinearLieMapPullback f g h hg hh b m n = _ at H
  simpa only [LieModuleHom.comp_apply, tensorCoefficientLieMap_tmul,
    LieModuleHom.restrictLieHom_toLinearMap, TensorProduct.LieModule.liftLie_apply] using H

/-- Original factor preservation and target vanishing give the actual source pullback vanishing. -/
theorem bilinearLieMapPullback_vanishes (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (b : P →ₗ⁅R,L'⁆ Q →ₗ[R] V)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h)
    (hbS : ∀ p ∈ S', ∀ q, b p q = 0) (hbT : ∀ p, ∀ q ∈ T', b p q = 0) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    (∀ m ∈ S, ∀ n, bilinearLieMapPullback f g h hg hh b m n = 0) ∧
      (∀ m, ∀ n ∈ T, bilinearLieMapPullback f g h hg hh b m n = 0) := by
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  constructor
  · intro m hm n
    rw [bilinearLieMapPullback_apply]
    exact hbS (g m) (hS hm) (h n)
  · intro m n hn
    rw [bilinearLieMapPullback_apply]
    exact hbT (g m) (h n) (hT hn)

/-- Bilinear descent respects the actual quotient tensor map through a changed Lie algebra. -/
theorem bilinearLieMapPullback_desc (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (b : P →ₗ⁅R,L'⁆ Q →ₗ[R] V)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h)
    (hbS : ∀ p ∈ S', ∀ q, b p q = 0) (hbT : ∀ p, ∀ q ∈ T', b p q = 0) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    let hv := bilinearLieMapPullback_vanishes f g h hg hh b S T S' T' hS hT hbS hbT
    ∀ t : (M ⧸ S) ⊗[R] (N ⧸ T),
      TensorProduct.LieModule.bilinearQuotientDesc S T
          (bilinearLieMapPullback f g h hg hh b) hv.1 hv.2 t =
        TensorProduct.LieModule.bilinearQuotientDesc S' T' b hbS hbT
          (TensorProduct.map (Submodule.mapQ S.toSubmodule S'.toSubmodule g hS)
            (Submodule.mapQ T.toSubmodule T'.toSubmodule h hT) t) := by
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    simp only [TensorProduct.LieModule.bilinearQuotientDesc_tmul_mk,
      bilinearLieMapPullback_apply, TensorProduct.map_tmul, Submodule.mapQ_apply]
  | add t u ht hu => rw [map_add, map_add, ht, hu]

/-- The descended pullback transforms every actual coproduct operator through U(f). -/
theorem bilinearLieMapPullback_desc_action (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (b : P →ₗ⁅R,L'⁆ Q →ₗ[R] V)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hS : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hT : T.toSubmodule ≤ T'.toSubmodule.comap h)
    (hbS : ∀ p ∈ S', ∀ q, b p q = 0) (hbT : ∀ p, ∀ q ∈ T', b p q = 0)
    (a : UniversalEnvelopingAlgebra R L) (t : (M ⧸ S) ⊗[R] (N ⧸ T)) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    let hv := bilinearLieMapPullback_vanishes f g h hg hh b S T S' T' hS hT hbS hbT
    let D := TensorProduct.LieModule.bilinearQuotientDesc S T
      (bilinearLieMapPullback f g h hg hh b) hv.1 hv.2
    D (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T)) a t) =
        LieModule.universalEnvelopingAction R L' V
          (UniversalEnvelopingAlgebra.map R f a) (D t) := by
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  let hv := bilinearLieMapPullback_vanishes f g h hg hh b S T S' T' hS hT hbS hbT
  let D := TensorProduct.LieModule.bilinearQuotientDesc S T
    (bilinearLieMapPullback f g h hg hh b) hv.1 hv.2
  calc
    D (Bialgebra.tensorRepresentation (LieModule.universalEnvelopingAction R L (M ⧸ S))
        (LieModule.universalEnvelopingAction R L (N ⧸ T)) a t) =
        LieModule.universalEnvelopingAction R L V a (D t) :=
      TensorProduct.LieModule.bilinearQuotientDesc_coproduct_action S T
        (bilinearLieMapPullback f g h hg hh b) hv.1 hv.2 a t
    _ = LieModule.universalEnvelopingAction R L' V
        (UniversalEnvelopingAlgebra.map R f a) (D t) :=
      universalEnvelopingAction_intertwines f (LinearMap.id : V →ₗ[R] V)
        (fun _ _ => rfl) a (D t)

end BilinearPullback

end LieHom
