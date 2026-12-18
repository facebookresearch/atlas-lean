/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassFunctor

/-!
# Indexed endomorphism-linear obstruction coordinates

An arbitrary diagram of original short complexes gives a diagram of annihilator
modules at any fixed testing object. If every original complex is short exact,
the native preadditive coyoneda diagram of its original mapped cokernels is
canonically isomorphic to this class-module diagram.

The isomorphism preserves original source-diagram maps and coefficient natural
transformations. The testing object supplies the fixed endomorphism-ring action.
The indexing category and the two abelian categories have independent universes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **Original short-complex diagrams give actual class-module diagrams.**
For \(\Sigma:J\to\operatorname{ShortComplex}(C)\) and testing object \(T\),
the value at \(j\) is the \(\operatorname{End}(T)^{\mathrm{op}}\)-module of
annihilator classes for \(\Sigma(j)\). Original \(J\)-maps act by first-derived
source transport. No short-exactness of the diagram is assumed here.
All displayed native category and left-exact contexts are retained.

Source: derived here. -/
def rightDerivedOneClassModuleFunctor (Σ : J ⥤ ShortComplex C) (T : D) :
    J ⥤ ModuleCat.{vD} (End T)ᵐᵒᵖ where
  obj j := ModuleCat.of (End T)ᵐᵒᵖ (F.rightDerivedOneKernelClasses (Σ.obj j) T)
  map f := ModuleCat.ofHom (F.rightDerivedOneClassSource (Σ.map f) T)
  map_id j := by
    apply ModuleCat.hom_ext
    rw [Σ.map_id, rightDerivedOneClassSource_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    rw [Σ.map_comp, rightDerivedOneClassSource_comp]
    rfl

/-- **Actual source-diagram transformations give class-module transformations.**
For \(\eta:\Sigma\Rightarrow\Sigma'\), its component at \(j\) acts by
\(R^1F(\eta_{j,1})\) on the original annihilator module. Naturality follows
from the original diagram square. The indexing category is arbitrary and its
universes are independent; all displayed native contexts are retained.

Source: derived here. -/
def rightDerivedOneClassModuleSource (Σ Σ' : J ⥤ ShortComplex C)
    (η : Σ ⟶ Σ') (T : D) :
    F.rightDerivedOneClassModuleFunctor Σ T ⟶ F.rightDerivedOneClassModuleFunctor Σ' T where
  app j := ModuleCat.ofHom (F.rightDerivedOneClassSource (η.app j) T)
  naturality f := by
    apply ModuleCat.hom_ext
    change (F.rightDerivedOneClassSource (η.app _) T).comp
        (F.rightDerivedOneClassSource (Σ.map f) T) =
      (F.rightDerivedOneClassSource (Σ'.map f) T).comp
        (F.rightDerivedOneClassSource (η.app _) T)
    rw [← rightDerivedOneClassSource_comp, ← rightDerivedOneClassSource_comp, η.naturality f]

/-- **Original short exact diagrams have natural linear cokernel coordinates.**
If each \(\Sigma(j)\) is short exact, its native cokernel coyoneda module at
\(T\) is naturally isomorphic to the indexed class module. Each component is
the actual endomorphism-linear coordinate equivalence, and the original
\(J\)-maps are retained. No derived comparison is assumed as an input.
The functor and categories have the displayed native contexts.

Source: derived here. -/
def rightDerivedOneClassModuleIso (Σ : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) (T : D) :
    (Σ ⋙ F.rightDerivedOneObstructionFunctor) ⋙ preadditiveCoyonedaObj T ≅
      F.rightDerivedOneClassModuleFunctor Σ T :=
  NatIso.ofComponents (fun j =>
    { hom := ModuleCat.ofHom
        (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T).toLinearMap
      inv := ModuleCat.ofHom
        (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        exact (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T).symm_apply_apply q
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        exact (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T).apply_symm_apply v }) (by
    intro j j' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change F.rightDerivedOneClassLinearEquiv (Σ.obj j') (hΣ j') T
        (q ≫ F.rightDerivedOneObstructionFunctor.map (Σ.map f)) =
      F.rightDerivedOneClassSource (Σ.map f) T
        (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T q)
    rw [rightDerivedOneObstructionFunctor_map]
    exact F.rightDerivedOneClassLinearEquiv_source (hΣ j) (hΣ j') (Σ.map f) T q)

variable {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

/-- **Actual coefficient maps give natural indexed linear class maps.**
For \(\alpha:F\Rightarrow G\), original diagram \(\Sigma\), and testing
object \(T\), its components are the actual first-derived coefficient class
maps. Naturality is original source/coefficient interchange. Both functors
and all three categories have the displayed native contexts.

Source: derived here. -/
def rightDerivedOneClassModuleCoefficient (α : F ⟶ G)
    (Σ : J ⥤ ShortComplex C) (T : D) :
    F.rightDerivedOneClassModuleFunctor Σ T ⟶ G.rightDerivedOneClassModuleFunctor Σ T where
  app j := ModuleCat.ofHom (rightDerivedOneClassCoefficient α (Σ.obj j) T)
  naturality f := by
    apply ModuleCat.hom_ext
    exact rightDerivedOneClassCoefficient_source α (Σ.map f) T

/-- **Indexed linear coordinates respect actual coefficient maps.** For
original short exact diagram \(\Sigma\), actual \(\alpha:F\Rightarrow G\),
and testing object \(T\), the native coefficient cokernel diagram map commutes
with the class-module isomorphisms. The original diagram maps and the
endomorphism-ring action are retained, in all displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassModuleIso_coefficient (α : F ⟶ G)
    (Σ : J ⥤ ShortComplex C) (hΣ : ∀ j : J, (Σ.obj j).ShortExact) (T : D) :
    whiskerRight (whiskerLeft Σ (rightDerivedOneObstructionFunctorCoefficient α))
        (preadditiveCoyonedaObj T) ≫ (G.rightDerivedOneClassModuleIso Σ hΣ T).hom =
      (F.rightDerivedOneClassModuleIso Σ hΣ T).hom ≫
        rightDerivedOneClassModuleCoefficient α Σ T := by
  apply NatTrans.ext
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  exact rightDerivedOneClassLinearEquiv_coefficient α (Σ.obj j) (hΣ j) T q

/-- **Indexed linear coordinates respect actual source-diagram maps.** For
original short exact diagrams \(\Sigma,\Sigma'\), actual
\(\eta:\Sigma\Rightarrow\Sigma'\), and testing object \(T\), the native
cokernel coyoneda map commutes with both class-module isomorphisms.
The three categories have independent universes and all displayed contexts are retained.

Source: derived here. -/
theorem rightDerivedOneClassModuleIso_source (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (Σ Σ' : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) (hΣ' : ∀ j : J, (Σ'.obj j).ShortExact)
    (η : Σ ⟶ Σ') (T : D) :
    whiskerRight (whiskerRight η F.rightDerivedOneObstructionFunctor)
        (preadditiveCoyonedaObj T) ≫ (F.rightDerivedOneClassModuleIso Σ' hΣ' T).hom =
      (F.rightDerivedOneClassModuleIso Σ hΣ T).hom ≫
        F.rightDerivedOneClassModuleSource Σ Σ' η T := by
  apply NatTrans.ext
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change F.rightDerivedOneClassLinearEquiv (Σ'.obj j) (hΣ' j) T
      (q ≫ F.rightDerivedOneObstructionFunctor.map (η.app j)) =
    F.rightDerivedOneClassSource (η.app j) T
      (F.rightDerivedOneClassLinearEquiv (Σ.obj j) (hΣ j) T q)
  rw [rightDerivedOneObstructionFunctor_map]
  exact F.rightDerivedOneClassLinearEquiv_source (hΣ j) (hΣ' j) (η.app j) T q

end CategoryTheory.Functor
