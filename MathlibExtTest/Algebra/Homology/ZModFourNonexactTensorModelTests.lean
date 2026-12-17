/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.AdditiveCoefficientEquivComposition
public import MathlibExt.Algebra.Homology.HomotopyCategory.AdditiveCoefficientHomologyConjugation
public import MathlibExtTest.Algebra.Homology.ZModFourRankTwoResolutionComparisonTests
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# A nonfaithful tensor functor on actual resolution models modulo four

Put $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. The additive functor
$T(M)=k\otimes_R M$ kills the nonzero scalar-two map of the regular module. It is
therefore nonfaithful. The original scalar-two chain map on the periodic resolution
is nonzero in every term, while its actual mapped chain map under $T$ is zero.

The original rank-two comparison homotopy equivalence maps to a homotopy equivalence
under $T$. Further tensoring with the regular module retains the raw coefficient
composition square. These are statements about the mapped complexes and their
homotopy classes; no exactness of $T$ is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourRankTwoResolutionComparison

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourNonexactTensorModel

/-- **Tensoring with the residue module.** For $R=\mathbb Z/4\mathbb Z$ and
$k=\mathbb Z/2\mathbb Z$, the additive coefficient functor is $T(M)=k\otimes_R M$.

Source: derived here.
-/
abbrev T : ModuleCat.{0} R ⥤ ModuleCat.{0} R := tensorLeft residue

/-- **Further tensoring with the regular module.** For $R=\mathbb Z/4\mathbb Z$,
the additive coefficient functor $U(M)=M\otimes_R R$ retains the raw comparison
square for successive tensor transport.

Source: derived here.
-/
abbrev U : ModuleCat.{0} R ⥤ ModuleCat.{0} R := tensorRight regular

/-- For $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and every $R$-module $M$,
the additive tensor functor $T(M)=k\otimes_R M$ sends the scalar-two coefficient
map on $M$ to zero.

Source: derived here.
-/
theorem tensor_scalar_two_zero (M : ModuleCat.{0} R) :
    T.map ((scalarTransformation 2).app M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | zero => simp only [map_zero]
  | tmul x m =>
    change (residue ◁ (scalarTransformation 2).app M) (x ⊗ₜ[R] m) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change x ⊗ₜ[R] ((2 : R) • m) = 0
    have hx : (2 : R) • x = 0 := by
      change reduction (2 : R) * x = 0
      rw [reduction_two, zero_mul]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hx, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The scalar-two coefficient map on the regular module over
$\mathbb Z/4\mathbb Z$ is nonzero, as it sends $1$ to $2\ne0$.

Source: derived here.
-/
theorem regular_scalar_two_ne_zero : (scalarTransformation 2).app regular ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R)
  change (2 : R) * 1 = 0 at hv
  exact (by decide : (2 : R) ≠ 0) (by simpa only [mul_one] using hv)

/-- The additive functor $T(M)=(\mathbb Z/2\mathbb Z)\otimes_{\mathbb Z/4\mathbb Z}M$
is nonfaithful: it kills the nonzero scalar-two map on the regular module.

Source: derived here.
-/
theorem tensor_not_faithful : ¬ T.Faithful := by
  intro h
  letI := h
  have hm : T.map ((scalarTransformation 2).app regular) =
      T.map (0 : regular ⟶ regular) := by
    rw [tensor_scalar_two_zero, Functor.map_zero]
  exact regular_scalar_two_ne_zero (T.map_injective hm)

/-- **The tensor image of a genuine injection is not monic.** For
$R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$, tensoring the original
injection $k\hookrightarrow R$, $1\mapsto2$, with $k$ destroys monicity.

Source: derived here.
-/
theorem tensor_injection_not_mono : ¬ Mono (T.map injection) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (T.map injection)).1 h
  change Function.Injective (residue ◁ injection) at hi
  exact tensor_injection_not_injective hi

/-- **Failure to preserve monomorphisms.** The additive functor
$T(M)=(\mathbb Z/2\mathbb Z)\otimes_{\mathbb Z/4\mathbb Z}M$ does not preserve
monomorphisms, as witnessed by the original inclusion $1\mapsto2$.

Source: derived here.
-/
theorem tensor_not_preservesMonomorphisms : ¬ T.PreservesMonomorphisms := by
  intro h
  letI := h
  letI : Mono injection := (ModuleCat.mono_iff_injective injection).2 injection_injective
  exact tensor_injection_not_mono (inferInstance : Mono (T.map injection))

/-- On the original periodic resolution of $\mathbb Z/2\mathbb Z$ over
$\mathbb Z/4\mathbb Z$, the nonzero scalar-two chain map has zero actual image
under tensoring with the residue module.

Source: derived here.
-/
theorem tensor_generated_two_zero :
    (T.mapHomologicalComplex (.down ℕ)).map (generatedHom 2).hom = 0 := by
  ext n
  change T.map ((generatedHom 2).hom.f n) = 0
  rw [generatedHom_f, tensor_scalar_two_zero]

/-- **The original mapped scalar-two homology action is zero.** On the actual
periodic resolution over $\mathbb Z/4\mathbb Z$, tensoring with
$k=\mathbb Z/2\mathbb Z$ sends the nonzero scalar-two chain map to zero on every
homology object of the mapped complex.

Source: derived here.
-/
theorem tensor_generated_two_homology_zero (n : ℕ) :
    HomologicalComplex.homologyMap
      ((T.mapHomologicalComplex (.down ℕ)).map (generatedHom 2).hom) n = 0 := by
  change (homologyFunctor (ModuleCat.{0} R) (.down ℕ) n).map
    ((T.mapHomologicalComplex (.down ℕ)).map (generatedHom 2).hom) = 0
  rw [tensor_generated_two_zero]
  exact (homologyFunctor (ModuleCat.{0} R) (.down ℕ) n).map_zero

/-- The actual inclusion/projection homotopy equivalence between the periodic and
rank-two resolutions over $\mathbb Z/4\mathbb Z$ maps under the additive tensor
functor $T(M)=(\mathbb Z/2\mathbb Z)\otimes_R M$ to an actual homotopy equivalence.

Source: derived here.
-/
def tensorComparison :
    HomotopyEquiv ((T.mapHomologicalComplex (.down ℕ)).obj resolution.complex)
      ((T.mapHomologicalComplex (.down ℕ)).obj wideResolution.complex) :=
  T.mapHomotopyEquiv actualComparison

/-- For tensoring with the residue module followed by tensoring with the regular
module over $\mathbb Z/4\mathbb Z$, the actual mapped comparison forward maps
satisfy the raw coefficient-composition square, without exactness assumptions.

Source: derived here.
-/
theorem tensorComparison_composition :
    (U.mapHomotopyEquiv tensorComparison).hom ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ U)) (.down ℕ)).hom.app
          wideResolution.complex =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ U)) (.down ℕ)).hom.app
          resolution.complex ≫ ((T ⋙ U).mapHomotopyEquiv actualComparison).hom :=
  HomologicalComplex.mappedHomotopyEquiv_comp_hom (.down ℕ) T U actualComparison

example : ¬ T.Faithful := tensor_not_faithful
example : ¬ Mono (T.map injection) := tensor_injection_not_mono
example : ¬ T.PreservesMonomorphisms := tensor_not_preservesMonomorphisms
example (n : ℕ) : (generatedHom 2).hom.f n ≠ 0 := generatedHom_two_f_ne_zero n
example : (T.mapHomologicalComplex (.down ℕ)).map (generatedHom 2).hom = 0 :=
  tensor_generated_two_zero
example (n : ℕ) : HomologicalComplex.homologyMap
    ((T.mapHomologicalComplex (.down ℕ)).map (generatedHom 2).hom) n = 0 :=
  tensor_generated_two_homology_zero n
example : Nonempty (HomotopyEquiv
    ((T.mapHomologicalComplex (.down ℕ)).obj resolution.complex)
    ((T.mapHomologicalComplex (.down ℕ)).obj wideResolution.complex)) := ⟨tensorComparison⟩

end MathlibExtTest.ZModFourNonexactTensorModel
