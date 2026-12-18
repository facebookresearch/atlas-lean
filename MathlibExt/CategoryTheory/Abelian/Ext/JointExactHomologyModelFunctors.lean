/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCokernelNaturality

/-!
# Actual joint kernel and cokernel model functors

The original complex maps of the earned relative-cycle and target-span models
satisfy identity and composition. Their proofs use the actual kernel/cokernel
charts and native homology functor laws. They give module-valued functors on the
original coefficient complexes, with the two target Ext worlds independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **The actual joint target homology map retains the original identity.**
For original `F,G,r,m,S,p`, each target component is the native homology map of
the exact image of the original identity complex map, hence fixes its vector.

Source: native exact-image and target homology functor identity laws.
-/
theorem jointExactHomologyTargetMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (p : (coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyTargetMap F G r (𝟙 S) m p = p := by
  apply Prod.ext
  · change ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map (𝟙 S))).hom p.1 = p.1
    rw [Functor.map_id, Functor.map_id] <;> rfl
  · change ((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map (𝟙 S))).hom p.2 = p.2
    rw [Functor.map_id, Functor.map_id] <;> rfl

/-- **The actual joint target homology map retains original ordered composition.**
For original `F,G,r,m,b:S→T,c:T→U,p`, the product target map of `b≫c` is the map
of `c` after the map of `b`, in the two actual independent target modules.

Source: native exact-image and target homology functor composition laws.
-/
theorem jointExactHomologyTargetMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)}
    (b : S ⟶ T) (c : T ⟶ U)
    (p : (coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyTargetMap F G r (b ≫ c) m p =
      jointExactHomologyTargetMap F G r c m (jointExactHomologyTargetMap F G r b m p) := by
  apply Prod.ext
  · change ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map (b ≫ c))).hom p.1 = _
    rw [Functor.map_comp, Functor.map_comp] <;> rfl
  · change ((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map (b ≫ c))).hom p.2 = _
    rw [Functor.map_comp, Functor.map_comp] <;> rfl

/-- **The actual joint homology-image quotient map retains the original identity.**
For original `F,G,r,m,S,z`, the quotient map fixes every class, as seen on its
actual target homology-pair representative.

Source: native quotient representatives and actual joint target-map identity.
-/
theorem jointExactHomologyCokernelMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (z : ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    jointExactHomologyCokernelMap F G r (𝟙 S) m z = z := by
  refine Quotient.inductionOn' z ?_
  intro p
  change Submodule.Quotient.mk (jointExactHomologyTargetMap F G r (𝟙 S) m p) =
    Submodule.Quotient.mk p
  rw [jointExactHomologyTargetMap_id]

/-- **The actual joint homology-image quotient retains original ordered composition.**
For original `F,G,r,m,b:S→T,c:T→U,z`, native quotient mapping transports the
same target homology-pair class first along `b` and then along `c`.

Source: actual target-map composition and native quotient representative equations.
-/
theorem jointExactHomologyCokernelMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U)
    (z : ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    jointExactHomologyCokernelMap F G r (b ≫ c) m z =
      jointExactHomologyCokernelMap F G r c m (jointExactHomologyCokernelMap F G r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro p
  change Submodule.Quotient.mk (jointExactHomologyTargetMap F G r (b ≫ c) m p) =
    Submodule.Quotient.mk (jointExactHomologyTargetMap F G r c m
      (jointExactHomologyTargetMap F G r b m p))
  rw [jointExactHomologyTargetMap_comp]

/-- **The actual relative joint-kernel model retains the original identity.**
For original `F,G,r,m,S,z`, the earned kernel chart identifies the model's
identity map with the native source homology identity on the actual kernel vector.

Source: actual original kernel-chart naturality and native homology identity.
-/
theorem jointExactHomologyKernelModelMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (z : jointExactHomologyKilledCycles F G r S m ⧸
      jointExactHomologyKilledBoundaries F G r S m) :
    jointExactHomologyKernelModelMap F G r (𝟙 S) m z = z := by
  apply (jointExactHomologyKernelEquiv F G r S m).injective
  apply Subtype.ext
  rw [jointExactHomologyKernelModelMap_naturality, Functor.map_id] <;> rfl

/-- **The actual relative joint-kernel model retains original ordered composition.**
For original `F,G,r,m,b:S→T,c:T→U,z`, both model routes have the same native
source homology value under the actual injective kernel quotient chart.

Source: earned kernel-chart naturality and native source homology composition.
-/
theorem jointExactHomologyKernelModelMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U)
    (z : jointExactHomologyKilledCycles F G r S m ⧸
      jointExactHomologyKilledBoundaries F G r S m) :
    jointExactHomologyKernelModelMap F G r (b ≫ c) m z =
      jointExactHomologyKernelModelMap F G r c m
        (jointExactHomologyKernelModelMap F G r b m z) := by
  apply (jointExactHomologyKernelEquiv F G r U m).injective
  apply Subtype.ext
  rw [jointExactHomologyKernelModelMap_naturality,
    jointExactHomologyKernelModelMap_naturality, jointExactHomologyKernelModelMap_naturality,
    Functor.map_comp] <;> rfl

/-- **The actual target cycle-span quotient retains the original identity.**
For original `F,G,r,m,S,z`, the earned cokernel chart reduces the model identity
law to identity on the actual joint homology-image quotient.

Source: actual original cokernel-chart naturality and native quotient identity.
-/
theorem jointExactHomologyCokernelModelMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (z : (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) :
    jointExactHomologyCokernelModelMap F G r (𝟙 S) m z = z := by
  apply (jointExactHomologyCokernelEquiv F G r S m).injective
  rw [jointExactHomologyCokernelModelMap_naturality, jointExactHomologyCokernelMap_id]

/-- **The actual target cycle-span quotient retains original ordered composition.**
For original `F,G,r,m,b:S→T,c:T→U,z`, its two quotient routes agree through the
earned cokernel chart and the actual target homology-image quotient composition.

Source: actual original cokernel-chart naturality and native quotient composition.
-/
theorem jointExactHomologyCokernelModelMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U)
    (z : (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) :
    jointExactHomologyCokernelModelMap F G r (b ≫ c) m z =
      jointExactHomologyCokernelModelMap F G r c m
        (jointExactHomologyCokernelModelMap F G r b m z) := by
  apply (jointExactHomologyCokernelEquiv F G r U m).injective
  rw [jointExactHomologyCokernelModelMap_naturality,
    jointExactHomologyCokernelModelMap_naturality, jointExactHomologyCokernelModelMap_naturality,
    jointExactHomologyCokernelMap_comp]

/-- **Actual relative joint-kernel models form a module-valued original-complex functor.**
For exact additive `F,G` with the displayed finite preservation, original `r,m`,
objects are jointly killed cycles modulo source boundaries; maps retain actual original cycle maps.

Source: earned original kernel model, quotient mapping, and proved identity/composition laws.
-/
def jointExactHomologyKernelModelFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{wC} A where
  obj S := ModuleCat.of A (jointExactHomologyKilledCycles F G r S m ⧸
    jointExactHomologyKilledBoundaries F G r S m)
  map b := ModuleCat.ofHom (jointExactHomologyKernelModelMap F G r b m)
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyKernelModelMap_id F G r m S
  map_comp b c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyKernelModelMap_comp F G r m b c

/-- **Actual joint target cycle-span quotients form a module-valued original-complex functor.**
For exact additive `F,G` with the displayed finite preservation, original `r,m`,
objects retain product boundaries plus the one source cycle image, and maps are actual product maps.

Source: earned original cokernel model, quotient mapping, and proved identity/composition laws.
-/
def jointExactHomologyCokernelModelFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{max wD wE} A where
  obj S := ModuleCat.of A ((coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
    coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
      jointExactHomologyCokernelSpan F G r S m)
  map b := ModuleCat.ofHom (jointExactHomologyCokernelModelMap F G r b m)
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyCokernelModelMap_id F G r m S
  map_comp b c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyCokernelModelMap_comp F G r m b c

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
