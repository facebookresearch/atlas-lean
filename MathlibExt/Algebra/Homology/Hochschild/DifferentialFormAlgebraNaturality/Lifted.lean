/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleCat.LiftedMaps
public import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality.Raw

/-!
# Differential-form naturality across independent carrier universes

A map of commutative k-algebras and a compatible k-linear coefficient map induce
Hochschild and coefficient-form chain maps in a common lifted module category.
The original algebra and coefficient carrier universes are independent.

The raw word-projection square gives the lifted chain square and hence its homology square.
The constructions use the existing symmetric Hochschild and zero-differential form complexes,
the general module-category lift maps, and the unscaled word of universal differentials.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe z uk uA uB uM uN

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type uk} [CommRing k]
  {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {M : Type uM} {N : Type uN} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

private theorem algebraWord_comm (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    ∀ i j, (ComplexShape.down ℕ).Rel i j →
      ((chainComplex k B N).d i j).hom.comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f i) =
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f j).comp
        ((chainComplex k A M).d i j).hom := by
  intro i j hij
  have hi : j + 1 = i := hij
  subst i
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_actionsComm A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI := Module.oppositeOfCommutingAction_isScalarTower A M (R := k)
  letI := Module.oppositeOfCommutingAction B N
  letI := Module.oppositeOfCommutingAction_actionsComm B N
  letI := Module.oppositeOfCommutingAction_smulComm B N (R := k)
  letI := Module.oppositeOfCommutingAction_isScalarTower B N (R := k)
  change ((ModuleCat.Algebra.Hochschild.chainComplex k B N).d (j + 1) j).hom.comp
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (j + 1)) =
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f j).comp
      ((ModuleCat.Algebra.Hochschild.chainComplex k A M).d (j + 1) j).hom
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d,
    ModuleCat.Algebra.Hochschild.chainComplex_d]
  exact ModuleCat.Algebra.Hochschild.linearMap_boundary_comm g.toNonUnitalAlgHom f hf
    (by intro a m; exact hf a m) j

/-- The actual Hochschild word maps f ⊗ g^{⊗n} define a chain map between the
native common lifts of the symmetric complexes, with independent A,B,M,N worlds. -/
def liftedOriginalAlgebraCoefficientMapAt.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) :
    ModuleCat.LiftedComplexMaps.complexAt.{max uk uA uB uM uN z} (chainComplex k A M) ⟶
      ModuleCat.LiftedComplexMaps.complexAt.{max uk uA uB uM uN z} (chainComplex k B N) :=
  ModuleCat.LiftedComplexMaps.mapAt.{max uk uA uB uM uN z}
    (fun n => ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n)
    (algebraWord_comm g f hf)

/-- On a lifted coefficient-first word, the map sends m to f(m) and each algebra
entry a_i to g(a_i), without changing the word order. -/
theorem liftedOriginalAlgebraCoefficientMapAt_tprod.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m)
    (n : ℕ) (m : M) (a : Fin n → A) :
    ((liftedOriginalAlgebraCoefficientMapAt.{z} g f hf).f n).hom
      (ULift.up (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
      ULift.up (f m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i))) := by
  change ULift.up (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
    (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = _
  rw [ModuleCat.Algebra.Hochschild.linearMap_tprod]

private def formDegreeMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (coefficientDifferentialFormComplex k A M).X n →ₗ[k]
      (coefficientDifferentialFormComplex k B N).X n :=
  (ULift.moduleEquiv : ULift.{uk} (N ⊗[B] (⋀[B]^n (KaehlerDifferential k B))) ≃ₗ[k]
    N ⊗[B] (⋀[B]^n (KaehlerDifferential k B))).symm.toLinearMap.comp
      ((coefficientFormAlgebraLinearMap g f hf n).comp
        (ULift.moduleEquiv : ULift.{uk} (M ⊗[A] (⋀[A]^n (KaehlerDifferential k A))) ≃ₗ[k]
          M ⊗[A] (⋀[A]^n (KaehlerDifferential k A))).toLinearMap)

private theorem formDegree_comm (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    ∀ i j, (ComplexShape.down ℕ).Rel i j →
      ((coefficientDifferentialFormComplex k B N).d i j).hom.comp (formDegreeMap g f hf i) =
        (formDegreeMap g f hf j).comp
          ((coefficientDifferentialFormComplex k A M).d i j).hom := by
  intro i j hij
  rw [coefficientDifferentialFormComplex_d_eq_zero,
    coefficientDifferentialFormComplex_d_eq_zero]
  simp only [ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The coefficient/form maps define a chain map between the native common lifts of
the existing zero-differential form complexes. Both the algebra and coefficient worlds
may change; the input f satisfies only the genuine g-semilinear scalar law. -/
def liftedCoefficientFormAlgebraMapAt.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) :
    ModuleCat.LiftedComplexMaps.complexAt.{max uk uA uB uM uN z}
        (coefficientDifferentialFormComplex k A M) ⟶
      ModuleCat.LiftedComplexMaps.complexAt.{max uk uA uB uM uN z}
        (coefficientDifferentialFormComplex k B N) :=
  ModuleCat.LiftedComplexMaps.mapAt.{max uk uA uB uM uN z}
    (formDegreeMap g f hf) (formDegree_comm g f hf)

/-- The form-chain map sends the lifted word m ⊗ da_1 ∧ ⋯ ∧ da_n to
f(m) ⊗ d(g(a_1)) ∧ ⋯ ∧ d(g(a_n)). The inner lift is the one already present
in the original form complex; the outer lift places both carrier worlds together. -/
theorem liftedCoefficientFormAlgebraMapAt_word.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m)
    (n : ℕ) (m : M) (a : Fin n → A) :
    ((liftedCoefficientFormAlgebraMapAt.{z} g f hf).f n).hom
      (ULift.up (ULift.up (m ⊗ₜ[A] exteriorPower.ιMulti A n
        (fun i => KaehlerDifferential.D k A (a i))))) =
      ULift.up (ULift.up (f m ⊗ₜ[B] exteriorPower.ιMulti B n
        (fun i => KaehlerDifferential.D k B (g (a i))))) := by
  change ULift.up (ULift.up (coefficientFormAlgebraLinearMap g f hf n
      (m ⊗ₜ[A] exteriorPower.ιMulti A n
        (fun i => KaehlerDifferential.D k A (a i))))) = _
  rw [coefficientFormAlgebraLinearMap_differentialWord]

/-- With independent A,B,M,N worlds, the unscaled form projections commute with
the lifted Hochschild and coefficient/form maps in their common module category.
No flatness, rationality or homology comparison isomorphism is required. -/
theorem coefficientDifferentialFormChainMap_algebra_lifted.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) :
    let FA := ModuleCat.uliftFunctor.{max uk uA uB uM uN z, max uk uA uM} k
    let FB := ModuleCat.uliftFunctor.{max uk uA uB uM uN z, max uk uB uN} k
    liftedOriginalAlgebraCoefficientMapAt.{z} g f hf ≫
        (FB.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (coefficientDifferentialFormChainMap k B N) =
      (FA.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (coefficientDifferentialFormChainMap k A M) ≫
        liftedCoefficientFormAlgebraMapAt.{z} g f hf := by
  dsimp only
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ULift.up (ULift.up (coefficientFormProjection k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x.down))) =
    ULift.up (ULift.up (coefficientFormAlgebraLinearMap g f hf n
      (coefficientFormProjection k A M n x.down)))
  exact congrArg (fun y => ULift.up (ULift.up y))
    (LinearMap.congr_fun (coefficientFormProjection_algebra g f hf n) x.down).symm

/-- Native homology applied to the lifted chain square gives the corresponding
Hochschild-to-form homology square, in every degree and with all carrier worlds independent. -/
theorem coefficientDifferentialFormHomologyMap_algebra_lifted.{z, uk, uA, uB, uM, uN}
    (g : A →ₐ[k] B) (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    let FA := ModuleCat.uliftFunctor.{max uk uA uB uM uN z, max uk uA uM} k
    let FB := ModuleCat.uliftFunctor.{max uk uA uB uM uN z, max uk uB uN} k
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA uB uM uN z} k)
      (ComplexShape.down ℕ) n
    H.map (liftedOriginalAlgebraCoefficientMapAt.{z} g f hf) ≫
        H.map ((FB.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (coefficientDifferentialFormChainMap k B N)) =
      H.map ((FA.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (coefficientDifferentialFormChainMap k A M)) ≫
        H.map (liftedCoefficientFormAlgebraMapAt.{z} g f hf) := by
  dsimp only
  simpa only [Functor.map_comp] using congrArg
    (fun φ => (HomologicalComplex.homologyFunctor
      (ModuleCat.{max uk uA uB uM uN z} k) (ComplexShape.down ℕ) n).map φ)
    (coefficientDifferentialFormChainMap_algebra_lifted.{z} g f hf)

end ModuleCat.Algebra.Hochschild.Symmetric
