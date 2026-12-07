/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCompletionCoefficients
public import MathlibExt.Algebra.Homology.Functor

/-!
# Coefficient and mixed-map naturality of tensor completion

The original tensor bifunctor and its native cochain transformation give
simultaneous coefficient and mixed-complex maps. The canonical product
comparison proves that the maps preserve the earned normalized models.
The existing completion maps and native homology comparisons then retain
the actual coefficient squares. Finite projectivity concerns the tensor
coefficient; no flatness is imposed on the weight modules.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex CochainComplex.HomComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficientNaturality

variable {R : Type u} [CommRing R] {U V : ModuleCat.{u} R}
  (f : U ⟶ V) {G H : GradedMixed R} (h : MixedMap G H)

local notation "FU" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "FV" => (ModuleCat.tensorBifunctorAt R).obj V
local notation "FCU" => FU.mapHomologicalComplex (.up ℤ)
local notation "FCV" => FV.mapHomologicalComplex (.up ℤ)
local notation "α" => (ModuleCat.tensorBifunctorAt R).map f

/-- The simultaneous coefficient and mixed-complex map uses the
original tensor bifunctor and native cochain transformation. -/
def mixedMap : MixedMap (TensorCoefficients.graded U G) (TensorCoefficients.graded V H) where
  map w := FCU.map (h.map w) ≫ (α.mapHomologicalComplex (.up ℤ)).app (H.weight w)
  epsilon w a b hab := by
    simp only [TensorCoefficients.graded, Cochain.map_v, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
      Category.assoc]
    rw [← Category.assoc, ← FU.map_comp, h.epsilon w a b hab, FU.map_comp,
      Category.assoc, α.naturality]

variable {p : ℤ} (M : NegativeCyclicModel G p) (N : NegativeCyclicModel H p)
  (g : M.complex ⟶ N.complex) (hg : IsNegativeCyclicMap h p M N g)

/-- The actual full coefficient map is the native mapped complex map
followed by the original tensor coefficient transformation. -/
def map : FCU.obj M.complex ⟶ FCV.obj N.complex :=
  FCU.map g ≫ (α.mapHomologicalComplex (.up ℤ)).app N.complex

/-- Its literal pure-tensor component records both original maps. -/
@[simp]
theorem map_tmul (n : ℤ) (u : U) (x : M.complex.X n) :
    (map f M N g).f n (u ⊗ₜ[R] x) = f u ⊗ₜ[R] g.f n x := rfl

variable [Module.Finite R U] [Module.Projective R U]
  [Module.Finite R V] [Module.Projective R V]

/-- Simultaneous coefficient and mixed maps preserve the earned actual
negative-product models. This is proved on their canonical product maps. -/
theorem map_isNegativeCyclic :
    IsNegativeCyclicMap (mixedMap f h) p (TensorCoefficients.model U M)
      (TensorCoefficients.model V N) (map f M N g) := by
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u x
  funext i
  have hi := congrArg (fun y => y i) (ConcreteCategory.congr_hom (hg n) x)
  change f u ⊗ₜ[R] ((N.termIso n).hom (g.f n x) i) =
    f u ⊗ₜ[R] ((h.map (p + (i : ℤ))).f (n - 2 * (i : ℤ)) ((M.termIso n).hom x i))
  exact congrArg (fun y => f u ⊗ₜ[R] y) hi

/-- The actual normalized coefficient map induces the existing native
map of the finite-column homotopy completions. -/
def completionMap :
    HomotopyCompletion.holim (TensorCoefficients.model U M) ⟶
      HomotopyCompletion.holim (TensorCoefficients.model V N) :=
  HomotopyCompletion.map (TensorCoefficients.model U M) (TensorCoefficients.model V N)
    (mixedMap f h) (map f M N g) (map_isNegativeCyclic f h M N g hg)

/-- The earned tensor models retain the original canonical completion
square for simultaneous coefficient and mixed maps. -/
@[reassoc]
theorem completion_naturality :
    HomotopyCompletion.comparison (TensorCoefficients.model U M) ≫
        completionMap f h M N g hg =
      map f M N g ≫ HomotopyCompletion.comparison (TensorCoefficients.model V N) :=
  HomotopyCompletion.comparison_naturality (TensorCoefficients.model U M)
    (TensorCoefficients.model V N) (mixedMap f h) (map f M N g)
      (map_isNegativeCyclic f h M N g hg)

/-- Flatness earned from projectivity gives the actual tensor/homology
chart of the normalized negative model. -/
def homologyIso (n : ℤ) :
    FU.obj (M.complex.homology n) ≅ (TensorCoefficients.model U M).complex.homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n FU).app M.complex).symm

/-- The coefficient and mixed-map homology square uses the native
transformation naturality and the actual normalized full map. -/
@[reassoc]
theorem homologyIso_naturality (n : ℤ) :
    ModuleCat.tensorHomAt R f (homologyMap g n) ≫ (homologyIso (U := V) N n).hom =
      (homologyIso M n).hom ≫ homologyMap (map f M N g) n := by
  let e := HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n FU
  let e' := HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n FV
  have hc : α.app (N.complex.homology n) ≫ (e'.app N.complex).inv =
      (e.app N.complex).inv ≫ homologyMap
        ((α.mapHomologicalComplex (.up ℤ)).app N.complex) n := by
    apply (cancel_epi (e.app N.complex).hom).1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      ← HomologicalComplex.mapHomologyFunctorIso_naturality_transformation,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht : ModuleCat.tensorHomAt R f (homologyMap g n) =
      FU.map (homologyMap g n) ≫ α.app (N.complex.homology n) := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro u x
    rfl
  rw [ht, Category.assoc, hc, ← Category.assoc]
  have hn := e.inv.naturality g
  change FU.map (homologyMap g n) ≫ (e.app N.complex).inv ≫ _ =
    (e.app M.complex).inv ≫ homologyMap (map f M N g) n
  rw [← Category.assoc, hn, Category.assoc, ← homologyMap_comp]
  rfl

/-- The existing full negative/holim homology comparison retains the
same actual simultaneous coefficient and mixed maps. -/
@[reassoc]
theorem completion_homology_naturality (n : ℤ) :
    homologyMap (map f M N g) n ≫
        (HomotopyCompletion.homologyIso (TensorCoefficients.model V N) n).hom =
      (HomotopyCompletion.homologyIso (TensorCoefficients.model U M) n).hom ≫
        homologyMap (completionMap f h M N g hg) n :=
  HomotopyCompletion.homologyIso_hom_naturality (TensorCoefficients.model U M)
    (TensorCoefficients.model V N) (mixedMap f h) (map f M N g)
      (map_isNegativeCyclic f h M N g hg) n

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficientNaturality
