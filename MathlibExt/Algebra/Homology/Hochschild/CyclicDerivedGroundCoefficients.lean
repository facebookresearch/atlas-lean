/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientTensor
public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarResolution
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Cyclic

/-!
# Derived ground coefficients on the canonical cyclic model

Resolve an arbitrary ground-ring coefficient module and tensor it with the
existing cyclic total complex. Native algebra maps and coefficient resolution
maps give the natural comparison. The model retains the existing cyclic
operators, horizontal maps and total signs.

If the algebra is projective over the ground ring, its tensor word modules and
the finite cyclic diagonals are projective. This earns flatness of the actual
cyclic terms and the comparison to ordinary ground coefficients. Arbitrary
coefficient bimodules do not by themselves supply a cyclic operator; the
coefficients in this module are ground-ring modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v v' w

namespace ModuleCat.Algebra.Hochschild.CyclicCoefficients

/-- The canonical cyclic total after the existing exact carrier lift, at an
independent additional height. Its bicomplex and total signs are unchanged. -/
def cyclicModel.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Algebra k A] :
    ChainComplex (ModuleCat.{max ground algebra lift} k) ℕ :=
  HomologicalComplex₂.total
    ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
        (NonUnital.cyclicBicomplex k A)) (.down ℕ)

/-- Ground projectivity of the algebra earns projectivity of every actual
lifted cyclic tensor-word cell. -/
private theorem cyclicCell_projective.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Algebra k A]
    [Module.Projective k A] (p q : ℕ) :
    Projective ((((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
        (NonUnital.cyclicBicomplex k A)).X p).X q) := by
  letI := AdjacentBar.tensorPower_projective k A q
  change Projective (ModuleCat.of k (ULift.{lift} (A ⊗[k] TensorPower k q A)))
  infer_instance

/-- Every term of the actual cyclic total is projective when the algebra is
ground-projective. The coproduct lifts use the native projective factorization
and canonical total coprojections, including independent carrier universes. -/
theorem cyclicModel_term_projective.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Algebra k A]
    [Module.Projective k A] (n : ℕ) : Projective ((cyclicModel.{lift} k A).X n) := by
  let B := (((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
    (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj (NonUnital.cyclicBicomplex k A)
  letI := HomologicalComplex₂.hasTotalDownNat B
  letI (p q : ℕ) : Projective ((B.X p).X q) := cyclicCell_projective.{lift} k A p q
  let J := (ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ)) ⁻¹' {n}
  let S (j : J) := (B.X j.val.1).X j.val.2
  change Projective (∐ S)
  refine { factors := ?_ }
  intro Z Y f e he
  refine ⟨Sigma.desc (fun j => Projective.factorThru (Sigma.ι S j ≫ f) e), ?_⟩
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_desc_assoc, Projective.factorThru_comp]

/-- The projective cyclic terms are flat, independently of the coefficient
module that will be tensored with this complex. -/
theorem cyclicModel_term_flat.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Algebra k A]
    [Module.Projective k A] (n : ℕ) : Module.Flat k ((cyclicModel.{lift} k A).X n) := by
  letI := cyclicModel_term_projective.{lift} k A n
  letI : Module.Projective k ((cyclicModel.{lift} k A).X n) := inferInstance
  infer_instance

variable (k : Type u) [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]

/-- The actual algebra map of cyclic bicomplexes induces the map of the two
common-world cyclic totals, retaining both original algebra universes. -/
def algebraMap (g : A →ₐ[k] B) :
    cyclicModel.{v'} k A ⟶ cyclicModel.{v} k B :=
  HomologicalComplex₂.total.map (NonUnital.cyclicBicomplexMap g.toNonUnitalAlgHom) (.down ℕ)

/-- An actual algebra map gives a natural transformation on resolved cyclic
ground-coefficient homology, without assuming coefficient flatness. -/
def algebraTransformation (g : A →ₐ[k] B) (n : ℕ) :
    ResolvedCoefficientTensor.homologyFunctor.{u, max u v v', w}
        k (cyclicModel.{v'} k A) n ⟶
      ResolvedCoefficientTensor.homologyFunctor.{u, max u v v', w}
        k (cyclicModel.{v} k B) n :=
  ResolvedCoefficientTensor.complexMap k (algebraMap k g) n

/-- The cyclic derived coefficient comparison combines the actual algebra map
with an arbitrary ground coefficient map on its native projective resolution. -/
def baseChange (g : A →ₐ[k] B) {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    (ResolvedCoefficientTensor.model k (cyclicModel.{v'} k A) M).homology n ⟶
      (ResolvedCoefficientTensor.model k (cyclicModel.{v} k B) N).homology n :=
  ResolvedCoefficientTensor.baseChange k (algebraMap k g) f n

/-- Algebra change and coefficient change commute in the actual resolved
cyclic coefficient model. -/
theorem baseChange_coefficient_naturality (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    baseChange k g f n =
      (algebraTransformation.{u, v, v', w} k g n).app M ≫
        (ResolvedCoefficientTensor.homologyFunctor k (cyclicModel.{v} k B) n).map f :=
  ResolvedCoefficientTensor.baseChange_commutes k (algebraMap k g) f n

/-- Ground projectivity of the actual algebra earns the comparison from
resolved to ordinary cyclic ground coefficients, including nonflat coefficients. -/
def ordinaryCoefficientIso.{lift, ground, algebra, coefficient}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Algebra k A]
    [Module.Projective k A] (M : ModuleCat.{max ground coefficient} k) (n : ℕ) :
    (ResolvedCoefficientTensor.model k (cyclicModel.{lift} k A) M).homology n ≅
      (ResolvedCoefficientTensor.ordinaryModel k (cyclicModel.{lift} k A) M).homology n := by
  letI (j : ℕ) : Module.Flat k ((cyclicModel.{lift} k A).X j) :=
    cyclicModel_term_flat.{lift} k A j
  exact ResolvedCoefficientTensor.ordinaryHomologyIsoOfFlatTerms k (cyclicModel.{lift} k A) M n

/-- The comparison to ordinary coefficients uses the actual native coefficient
augmentation on homology. -/
theorem ordinaryCoefficientIso_hom [Module.Projective k A]
    (M : ModuleCat.{max u w} k) (n : ℕ) :
    (ordinaryCoefficientIso.{v', u, v, w} k A M n).hom =
      HomologicalComplex.homologyMap
        (ResolvedCoefficientTensor.augmentation k (cyclicModel.{v'} k A) M) n := rfl

/-- The ordinary cyclic coefficient comparison commutes with actual algebra and
coefficient changes. Its isomorphisms are earned from ground-projective algebras. -/
theorem ordinaryCoefficientIso_baseChange [Module.Projective k A] [Module.Projective k B]
    (g : A →ₐ[k] B) {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    baseChange k g f n ≫ (ordinaryCoefficientIso.{v, u, v', w} k B N n).hom =
      (ordinaryCoefficientIso.{v', u, v, w} k A M n).hom ≫
        HomologicalComplex.homologyMap
          (ResolvedCoefficientTensor.ordinaryBaseChange k (algebraMap k g) f) n := by
  rw [ordinaryCoefficientIso_hom, ordinaryCoefficientIso_hom]
  have h := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (ResolvedCoefficientTensor.augmentation_baseChange k (algebraMap k g) f)
  simpa only [baseChange, ResolvedCoefficientTensor.baseChange_eq_homologyMap,
    HomologicalComplex.homologyMap_comp] using h

end ModuleCat.Algebra.Hochschild.CyclicCoefficients
