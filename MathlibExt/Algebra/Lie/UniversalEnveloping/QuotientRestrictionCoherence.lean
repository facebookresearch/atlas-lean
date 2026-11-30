/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientRestriction
public import MathlibExt.Algebra.Lie.QuotientIsomorphismCoherence
public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Enveloping quotient comparisons and native scalar restriction

The actual quotient of pulled-back Lie coefficients identifies with the native scalar
restriction of the original enveloping quotient. Its module linearity follows from the
quotient action equation and the enveloping universal property. The comparisons retain
coefficient values and satisfy the native restriction identity and composition constraints.
Joint coefficient maps satisfy the same constraints on their genuine quotient carriers.
-/

@[expose] public section
noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory

namespace LieSubmodule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M] [LieModule R L' M]

/-- The actual restricted Lie quotient is the native restricted enveloping coefficient object. -/
def envelopingRestrictQuotientIso (f : L →ₗ⁅R⁆ L') (S : LieSubmodule R L' M) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    let X : ModuleCat (UniversalEnvelopingAlgebra R L) := by
      letI := LieModule.universalEnvelopingModule R L (M ⧸ restrictLieHom f S)
      exact ModuleCat.of (UniversalEnvelopingAlgebra R L) (M ⧸ restrictLieHom f S)
    let Y : ModuleCat (UniversalEnvelopingAlgebra R L) := by
      letI := LieModule.universalEnvelopingModule R L' (M ⧸ S)
      exact (ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj
        (ModuleCat.of (UniversalEnvelopingAlgebra R L') (M ⧸ S))
    X ≅ Y := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  let X : ModuleCat (UniversalEnvelopingAlgebra R L) := by
    letI := LieModule.universalEnvelopingModule R L (M ⧸ restrictLieHom f S)
    exact ModuleCat.of (UniversalEnvelopingAlgebra R L) (M ⧸ restrictLieHom f S)
  let Y : ModuleCat (UniversalEnvelopingAlgebra R L) := by
    letI := LieModule.universalEnvelopingModule R L' (M ⧸ S)
    exact (ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj
      (ModuleCat.of (UniversalEnvelopingAlgebra R L') (M ⧸ S))
  let e := restrictQuotientLinearEquiv f S
  have he (x : L) (q : M ⧸ restrictLieHom f S) : e ⁅x, q⁆ = ⁅f x, e q⁆ := by
    change e (LieSubmodule.Quotient.actionAsEndoMap (restrictLieHom f S) x q) =
      LieSubmodule.Quotient.actionAsEndoMap S (f x) (e q)
    exact LinearMap.congr_fun (restrictQuotientLinearEquiv_action f S x) q
  let φ : (forget₂ (ModuleCat (UniversalEnvelopingAlgebra R L)) AddCommGrpCat).obj X ≅
      (forget₂ (ModuleCat (UniversalEnvelopingAlgebra R L)) AddCommGrpCat).obj Y :=
    e.toAddEquiv.toAddCommGrpIso
  exact ModuleCat.isoMk φ (by
    intro a
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro q
    change LieModule.universalEnvelopingAction R L' (M ⧸ S)
        (UniversalEnvelopingAlgebra.map R f a) (e q) =
      e (LieModule.universalEnvelopingAction R L (M ⧸ restrictLieHom f S) a q)
    exact (LieHom.universalEnvelopingAction_intertwines f e.toLinearMap he a q).symm)

/-- The enveloping restriction comparison retains each original represented quotient vector. -/
theorem envelopingRestrictQuotientIso_hom_mk (f : L →ₗ⁅R⁆ L')
    (S : LieSubmodule R L' M) (m : M) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    ((envelopingRestrictQuotientIso f S).hom).hom (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk m : M ⧸ S) := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  change restrictQuotientLinearEquiv f S (Submodule.Quotient.mk m) = _
  exact restrictQuotientLinearEquiv_mk f S m

/-- The inverse comparison retains the same quotient representative with its pulled-back action. -/
theorem envelopingRestrictQuotientIso_inv_mk (f : L →ₗ⁅R⁆ L')
    (S : LieSubmodule R L' M) (m : M) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    ((envelopingRestrictQuotientIso f S).inv).hom (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk m : M ⧸ restrictLieHom f S) := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  change (restrictQuotientLinearEquiv f S).symm (Submodule.Quotient.mk m) = _
  exact restrictQuotientLinearEquiv_symm_mk f S m

section CoefficientNaturality

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- The actual enveloping comparison is natural in coefficients from independent universes. -/
theorem envelopingRestrictQuotientIso_naturality (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ⁅R,L'⁆ N) (S : LieSubmodule R L' M) (T : LieSubmodule R L' N)
    (h : S ≤ T.comap g) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    letI := LieModule.compLieHom N f
    let h' : restrictLieHom f S ≤
        (restrictLieHom f T).comap (LieModuleHom.restrictLieHom f g) := by
      intro m hm
      exact h hm
    ∀ q : M ⧸ restrictLieHom f S,
      ((envelopingRestrictQuotientIso f T).hom).hom
          (mapQ (restrictLieHom f S) (restrictLieHom f T)
            (LieModuleHom.restrictLieHom f g) h' q) =
        mapQ S T g h (((envelopingRestrictQuotientIso f S).hom).hom q) := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  letI := LieModule.compLieHom N f
  dsimp only
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m => rfl

end CoefficientNaturality

/-- Quotient comparison along the identity agrees with the native restriction identity map. -/
theorem envelopingRestrictQuotientIso_id_mk (S : LieSubmodule R L' M) (m : M) :
    letI := LieModule.universalEnvelopingModule R L' (M ⧸ S)
    let hId : (UniversalEnvelopingAlgebra.map R (LieHom.id : L' →ₗ⁅R⁆ L')).toRingHom =
        RingHom.id (UniversalEnvelopingAlgebra R L') :=
      congrArg (fun k : UniversalEnvelopingAlgebra R L' →ₐ[R]
        UniversalEnvelopingAlgebra R L' => k.toRingHom)
          (UniversalEnvelopingAlgebra.map_id R (L := L'))
    ((ModuleCat.restrictScalarsId'App
      (UniversalEnvelopingAlgebra.map R (LieHom.id : L' →ₗ⁅R⁆ L')).toRingHom hId
        (ModuleCat.of (UniversalEnvelopingAlgebra R L') (M ⧸ S))).hom).hom
          (((envelopingRestrictQuotientIso (LieHom.id : L' →ₗ⁅R⁆ L') S).hom).hom
            (Submodule.Quotient.mk m)) = (Submodule.Quotient.mk m : M ⧸ S) := by
  letI := LieModule.universalEnvelopingModule R L' (M ⧸ S)
  change restrictQuotientLinearEquiv (LieHom.id : L' →ₗ⁅R⁆ L') S
    (Submodule.Quotient.mk m) = _
  exact restrictQuotientLinearEquiv_mk _ S m

end LieSubmodule

namespace LieSubmodule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L'' P] [LieModule R L'' P]

/-- Quotient comparisons satisfy the actual native composition constraint for restriction. -/
theorem envelopingRestrictQuotientIso_comp_mk (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    (S : LieSubmodule R L'' P) (m : P) :
    letI := LieModule.universalEnvelopingModule R L'' (P ⧸ S)
    let hComp : (UniversalEnvelopingAlgebra.map R (g.comp f)).toRingHom =
        (UniversalEnvelopingAlgebra.map R g).toRingHom.comp
          (UniversalEnvelopingAlgebra.map R f).toRingHom :=
      congrArg (fun k : UniversalEnvelopingAlgebra R L →ₐ[R]
        UniversalEnvelopingAlgebra R L'' => k.toRingHom)
          (UniversalEnvelopingAlgebra.map_comp R f g)
    let κ := ModuleCat.restrictScalarsComp'App
      (UniversalEnvelopingAlgebra.map R f).toRingHom
      (UniversalEnvelopingAlgebra.map R g).toRingHom
      (UniversalEnvelopingAlgebra.map R (g.comp f)).toRingHom hComp
      (ModuleCat.of (UniversalEnvelopingAlgebra R L'') (P ⧸ S))
    letI := LieRingModule.compLieHom P g
    letI := LieModule.compLieHom P g
    (κ.hom).hom (((envelopingRestrictQuotientIso (g.comp f) S).hom).hom
        (Submodule.Quotient.mk m)) =
      (((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).map
        (envelopingRestrictQuotientIso g S).hom).hom)
          (((envelopingRestrictQuotientIso f (restrictLieHom g S)).hom).hom
            (Submodule.Quotient.mk m)) := by
  change (Submodule.Quotient.mk m : P ⧸ S) = Submodule.Quotient.mk m
  rfl

end LieSubmodule

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The joint identity quotient map agrees with the native scalar-restriction identity. -/
theorem restrictedQuotientMap_id (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    let hId : (UniversalEnvelopingAlgebra.map R (LieHom.id : L →ₗ⁅R⁆ L)).toRingHom =
        RingHom.id (UniversalEnvelopingAlgebra R L) :=
      congrArg (fun k : UniversalEnvelopingAlgebra R L →ₐ[R]
        UniversalEnvelopingAlgebra R L => k.toRingHom)
          (UniversalEnvelopingAlgebra.map_id R (L := L))
    let κ := ModuleCat.restrictScalarsId'App
      (UniversalEnvelopingAlgebra.map R (LieHom.id : L →ₗ⁅R⁆ L)).toRingHom hId
      (ModuleCat.of (UniversalEnvelopingAlgebra R L) (M ⧸ S))
    ∀ q : M ⧸ S,
      (κ.hom).hom (restrictedQuotientMap (LieHom.id : L →ₗ⁅R⁆ L)
        (LinearMap.id : M →ₗ[R] M) (fun _ _ => rfl) S S (fun _ hm => hm) q) = q := by
  dsimp only
  intro q
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S q
  rfl

section Composition

variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L'' P] [LieModule R L'' P]

/-- Joint quotient maps compose through the native restriction constraint in all carrier worlds. -/
theorem restrictedQuotientMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    (a : M →ₗ[R] N) (b : N →ₗ[R] P)
    (ha : ∀ x m, a ⁅x, m⁆ = ⁅f x, a m⁆)
    (hb : ∀ x n, b ⁅x, n⁆ = ⁅g x, b n⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L' N) (V : LieSubmodule R L'' P)
    (hS : S.toSubmodule ≤ T.toSubmodule.comap a)
    (hT : T.toSubmodule ≤ V.toSubmodule.comap b) :
    let hba : ∀ x m, (b.comp a) ⁅x, m⁆ = ⁅(g.comp f) x, (b.comp a) m⁆ := by
      intro x m
      change b (a ⁅x, m⁆) = ⁅g (f x), b (a m)⁆
      rw [ha, hb]
    let hSV : S.toSubmodule ≤ V.toSubmodule.comap (b.comp a) := by
      intro m hm
      exact hT (hS hm)
    letI := LieModule.universalEnvelopingModule R L'' (P ⧸ V)
    let hComp : (UniversalEnvelopingAlgebra.map R (g.comp f)).toRingHom =
        (UniversalEnvelopingAlgebra.map R g).toRingHom.comp
          (UniversalEnvelopingAlgebra.map R f).toRingHom :=
      congrArg (fun k : UniversalEnvelopingAlgebra R L →ₐ[R]
        UniversalEnvelopingAlgebra R L'' => k.toRingHom)
          (UniversalEnvelopingAlgebra.map_comp R f g)
    let κ := ModuleCat.restrictScalarsComp'App
      (UniversalEnvelopingAlgebra.map R f).toRingHom
      (UniversalEnvelopingAlgebra.map R g).toRingHom
      (UniversalEnvelopingAlgebra.map R (g.comp f)).toRingHom hComp
      (ModuleCat.of (UniversalEnvelopingAlgebra R L'') (P ⧸ V))
    ∀ q : M ⧸ S,
      (κ.hom).hom (restrictedQuotientMap (g.comp f) (b.comp a) hba S V hSV q) =
        restrictedQuotientMap g b hb T V hT (restrictedQuotientMap f a ha S T hS q) := by
  dsimp only
  intro q
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S q
  rfl

end Composition

end LieHom
