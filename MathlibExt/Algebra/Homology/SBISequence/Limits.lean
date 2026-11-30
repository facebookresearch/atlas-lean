/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SBISequence.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Universal limits of SBI diagrams

The existing indexing functor followed by the native limit functor assembles
the ordinary and cyclic terms and the actual I, S and B maps. The native limit
functor preserves zero morphisms because it is a right adjoint.

The universal cone is proved from the limiting component cones. No abelian
category, exactness of an SBI sequence or exactness of inverse limits is an
input or conclusion. Coefficient and indexing universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v j j'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {J : Type j} [Category.{j'} J]

/-- Actual component limit cones determine the universal property of an SBI cone. -/
def isLimitOfEvaluations {K : J ⥤ NatSBIDiagram (A := C)} (c : Cone K)
    (hH : ∀ n : ℕ, IsLimit ((evalH n).mapCone c))
    (hHC : ∀ n : ℕ, IsLimit ((evalHC n).mapCone c)) : IsLimit c where
  lift s :=
    { hMap n := (hH n).lift ((evalH n).mapCone s)
      hcMap n := (hHC n).lift ((evalHC n).mapCone s)
      I_naturality n := by
        apply (hHC n).hom_ext
        intro r
        change (s.pt.I n ≫ (hHC n).lift ((evalHC n).mapCone s)) ≫
            (c.π.app r).hcMap n =
          ((hH n).lift ((evalH n).mapCone s) ≫ c.pt.I n) ≫ (c.π.app r).hcMap n
        rw [Category.assoc, (hHC n).fac ((evalHC n).mapCone s) r]
        rw [Category.assoc, (c.π.app r).I_naturality, ← Category.assoc,
          (hH n).fac ((evalH n).mapCone s) r]
        exact (s.π.app r).I_naturality n
      S_naturality n := by
        apply (hHC n).hom_ext
        intro r
        change (s.pt.S n ≫ (hHC n).lift ((evalHC n).mapCone s)) ≫
            (c.π.app r).hcMap n =
          ((hHC (n + 2)).lift ((evalHC (n + 2)).mapCone s) ≫ c.pt.S n) ≫
            (c.π.app r).hcMap n
        rw [Category.assoc, (hHC n).fac ((evalHC n).mapCone s) r]
        rw [Category.assoc, (c.π.app r).S_naturality, ← Category.assoc,
          (hHC (n + 2)).fac ((evalHC (n + 2)).mapCone s) r]
        exact (s.π.app r).S_naturality n
      B_naturality n := by
        apply (hH (n + 1)).hom_ext
        intro r
        change (s.pt.B n ≫ (hH (n + 1)).lift ((evalH (n + 1)).mapCone s)) ≫
            (c.π.app r).hMap (n + 1) =
          ((hHC n).lift ((evalHC n).mapCone s) ≫ c.pt.B n) ≫ (c.π.app r).hMap (n + 1)
        rw [Category.assoc, (hH (n + 1)).fac ((evalH (n + 1)).mapCone s) r]
        rw [Category.assoc, (c.π.app r).B_naturality, ← Category.assoc,
          (hHC n).fac ((evalHC n).mapCone s) r]
        exact (s.π.app r).B_naturality n }
  fac s r := by
    apply hom_ext
    · intro n; exact (hH n).fac ((evalH n).mapCone s) r
    · intro n; exact (hHC n).fac ((evalHC n).mapCone s) r
  uniq s m w := by
    apply hom_ext
    · intro n
      exact (hH n).uniq ((evalH n).mapCone s) (m.hMap n)
        (fun r => congrArg (fun f => f.hMap n) (w r))
    · intro n
      exact (hHC n).uniq ((evalHC n).mapCone s) (m.hcMap n)
        (fun r => congrArg (fun f => f.hcMap n) (w r))

variable [HasLimitsOfShape J C]

/-- Pointwise native limits assemble the existing SBI diagram, with no new encoding. -/
def limitFunctor : (J ⥤ NatSBIDiagram (A := C)) ⥤ NatSBIDiagram (A := C) := by
  letI : (lim (J := J) (C := C)).PreservesZeroMorphisms := by infer_instance
  exact indexingFunctor ⋙ mapFunctor (lim (J := J) (C := C))

/-- The ordinary and cyclic terms are the native limits of the corresponding term diagrams. -/
abbrev limitDiagram (K : J ⥤ NatSBIDiagram (A := C)) : NatSBIDiagram (A := C) :=
  limitFunctor.obj K

/-- The ordinary limit term is the native coefficient-category limit. -/
@[simp]
theorem limit_diagram_H (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (limitDiagram K).H n = Limits.limit (K ⋙ evalH n) := rfl

/-- The cyclic limit term is the native coefficient-category limit. -/
@[simp]
theorem limit_diagram_HC (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (limitDiagram K).HC n = Limits.limit (K ⋙ evalHC n) := rfl

/-- Actual native term projections form an SBI morphism to each stage. -/
def πLimit (K : J ⥤ NatSBIDiagram (A := C)) (r : J) : limitDiagram K ⟶ K.obj r where
  hMap n := limit.π (K ⋙ evalH n) r
  hcMap n := limit.π (K ⋙ evalHC n) r
  I_naturality n := limMap_π ((indexingFunctor.obj K).I n) r
  S_naturality n := limMap_π ((indexingFunctor.obj K).S n) r
  B_naturality n := limMap_π ((indexingFunctor.obj K).B n) r

/-- The native stage projections are the legs of a cone in the existing SBI category. -/
def limitCone (K : J ⥤ NatSBIDiagram (A := C)) : Cone K where
  pt := limitDiagram K
  π :=
    { app := πLimit K
      naturality := fun {r s} f => by
        apply hom_ext
        · intro n
          change (𝟙 _) ≫ limit.π (K ⋙ evalH n) s =
            limit.π (K ⋙ evalH n) r ≫ (K.map f).hMap n
          rw [Category.id_comp]
          exact (limit.w (K ⋙ evalH n) f).symm
        · intro n
          change (𝟙 _) ≫ limit.π (K ⋙ evalHC n) s =
            limit.π (K ⋙ evalHC n) r ≫ (K.map f).hcMap n
          rw [Category.id_comp]
          exact (limit.w (K ⋙ evalHC n) f).symm }

/-- Evaluating the actual ordinary projection cone gives a native limit cone. -/
def limitConeEvaluationH (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    IsLimit ((evalH n).mapCone (limitCone K)) :=
  IsLimit.ofIsoLimit (limit.isLimit (K ⋙ evalH n))
    (Cone.ext (Iso.refl _) (by intro r; simp))

/-- Evaluating the actual cyclic projection cone gives a native limit cone. -/
def limitConeEvaluationHC (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    IsLimit ((evalHC n).mapCone (limitCone K)) :=
  IsLimit.ofIsoLimit (limit.isLimit (K ⋙ evalHC n))
    (Cone.ext (Iso.refl _) (by intro r; simp))

/-- The assembled SBI projection cone has its actual universal property. -/
def limitConeIsLimit (K : J ⥤ NatSBIDiagram (A := C)) : IsLimit (limitCone K) :=
  isLimitOfEvaluations (limitCone K) (limitConeEvaluationH K) (limitConeEvaluationHC K)

/-- Coefficient-category limits of a fixed shape provide limits of the same SBI shape. -/
instance : HasLimitsOfShape J (NatSBIDiagram (A := C)) where
  has_limit K := HasLimit.mk ⟨limitCone K, limitConeIsLimit K⟩

/-- The native chosen categorical SBI limit is the assembled limit diagram. -/
def categoricalLimitIso (K : J ⥤ NatSBIDiagram (A := C)) : Limits.limit K ≅ limitDiagram K :=
  (limit.isLimit K).conePointUniqueUpToIso (limitConeIsLimit K)

/-- The native chosen-limit comparison follows each actual SBI stage projection. -/
@[reassoc]
theorem categorical_limit_iso_π (K : J ⥤ NatSBIDiagram (A := C)) (r : J) :
    (categoricalLimitIso K).hom ≫ πLimit K r = Limits.limit.π K r := by
  change (limitConeIsLimit K).lift (limit.cone K) ≫ πLimit K r = Limits.limit.π K r
  exact (limitConeIsLimit K).fac (limit.cone K) r

/-- A compatible actual cone gives the native universal SBI lift. -/
def limitLift {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) : s.pt ⟶ limitDiagram K :=
  (limitConeIsLimit K).lift s

/-- The lift follows each actual compatible SBI stage map. -/
@[reassoc]
theorem limit_lift_π {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) (r : J) :
    limitLift s ≫ πLimit K r = s.π.app r := (limitConeIsLimit K).fac s r

/-- The native categorical cone lift agrees with the assembled SBI lift. -/
@[reassoc]
theorem categorical_limit_iso_lift {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) :
    Limits.limit.lift K s ≫ (categoricalLimitIso K).hom = limitLift s := by
  apply (limitConeIsLimit K).hom_ext
  intro r
  rw [Category.assoc, categorical_limit_iso_π, limit.lift_π, limit_lift_π]

/-- The ordinary component of the universal lift is the existing native component lift. -/
@[simp]
theorem limit_lift_hMap {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) (n : ℕ) :
    (limitLift s).hMap n = limit.lift (K ⋙ evalH n) ((evalH n).mapCone s) := by
  apply limit.hom_ext
  intro r
  exact (congrArg (fun f => f.hMap n) (limit_lift_π s r)).trans (limit.lift_π _ r).symm

/-- The cyclic component of the universal lift is the existing native component lift. -/
@[simp]
theorem limit_lift_hcMap {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) (n : ℕ) :
    (limitLift s).hcMap n = limit.lift (K ⋙ evalHC n) ((evalHC n).mapCone s) := by
  apply limit.hom_ext
  intro r
  exact (congrArg (fun f => f.hcMap n) (limit_lift_π s r)).trans (limit.lift_π _ r).symm

/-- SBI maps into the assembled limit are determined by all actual stage legs. -/
theorem limit_hom_ext (K : J ⥤ NatSBIDiagram (A := C))
    {X : NatSBIDiagram (A := C)} {f g : X ⟶ limitDiagram K}
    (h : ∀ r : J, f ≫ πLimit K r = g ≫ πLimit K r) : f = g :=
  (limitConeIsLimit K).hom_ext h

/-- A transformation of actual SBI diagrams commutes with every native limit projection. -/
@[reassoc]
theorem limit_map_π {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) (r : J) :
    limitFunctor.map τ ≫ πLimit L r = πLimit K r ≫ τ.app r := by
  apply hom_ext
  · intro n; exact limMap_π (Functor.whiskerRight τ (evalH n)) r
  · intro n; exact limMap_π (Functor.whiskerRight τ (evalHC n)) r


/-- The SBI cone lift follows an actual transformation of the indexed diagrams. -/
@[reassoc]
theorem limit_lift_map {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) (s : Cone K) :
    limitLift s ≫ limitFunctor.map τ = limitLift ((Cone.postcompose τ).obj s) := by
  apply limit_hom_ext L
  intro r
  rw [Category.assoc, limit_map_π, ← Category.assoc, limit_lift_π, limit_lift_π]
  rfl

end CategoryTheory.NatSBIDiagram
