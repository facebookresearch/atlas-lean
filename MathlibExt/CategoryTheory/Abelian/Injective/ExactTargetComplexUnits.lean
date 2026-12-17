/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactTargetUnits
public import Mathlib.Algebra.Homology.Functor

/-!
# Actual augmentation units on complexes of selected models

Let $P_X$ be actual injective resolutions in an abelian category $C$, and let
$F:C\to D$ be additive. The ordinary degree-zero unit determines a morphism of
complexes from $FK$ to the complex obtained by applying $X\mapsto H^0(FP_X)$
to each original term of $K$. Its components are the original mapped
augmentation-to-cycles maps followed by the class projections.

For additive $E:D\to A$ preserving homology, the actual target charts prolong
these complex units. The resulting squares are equalities of complex maps,
including each original differential. At termwise injective complexes the
unit itself is an isomorphism of complexes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uA vA w

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]
variable {I : Type w} (c : ComplexShape I)

/-- **The actual ordinary model complex.** For $K$ of shape $c$, apply
$X\mapsto H^n(FP_X)$ to its terms and the actual selected descents to its
differentials. No new resolution of $K$ is chosen.

Source: derived here.
-/
def ordinaryModelComplex (n : ℕ) (K : HomologicalComplex C c) : HomologicalComplex D c :=
  ((cohomologyModels P F n).mapHomologicalComplex c).obj K

@[simp] lemma ordinaryModelComplex_X (n : ℕ) (K : HomologicalComplex C c) (i : I) :
    (ordinaryModelComplex P F c n K).X i = (cohomologyModels P F n).obj (K.X i) := rfl

@[simp] lemma ordinaryModelComplex_d (n : ℕ) (K : HomologicalComplex C c) (i j : I) :
    (ordinaryModelComplex P F c n K).d i j =
      (cohomologyModels P F n).map (K.d i j) := rfl

/-- **The original complex augmentation unit.** Its $i$th component is the
ordinary selected-model unit of the original object $K^i$.

Source: derived here.
-/
def ordinaryComplexUnit (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj K ⟶ ordinaryModelComplex P F c 0 K :=
  ((unitModels P F).mapHomologicalComplex c).app K

@[simp] lemma ordinaryComplexUnit_f (K : HomologicalComplex C c) (i : I) :
    (ordinaryComplexUnit P F c K).f i = (unitModels P F).app (K.X i) := rfl

/-- **The original augmentation-and-class component.** The complex unit at $i$
is exactly $\ell_i\pi_i$, where $\ell_i$ is the mapped augmentation to cycles
of $FP_{K^i}$ and $\pi_i$ is its original degree-zero homology projection.

Source: derived here.
-/
lemma ordinaryComplexUnit_f_augmentation (K : HomologicalComplex C c) (i : I) :
    (ordinaryComplexUnit P F c K).f i =
      (P (K.X i)).toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P (K.X i)).cocomplex)).hom :=
  unitModels_app P F (K.X i)

/-- **The original differential square.** The unit commutes with the actual
original differential $d_K^{i,j}$ and the chosen homology-model differential.

Source: derived here.
-/
@[reassoc]
lemma ordinaryComplexUnit_d (K : HomologicalComplex C c) (i j : I) :
    F.map (K.d i j) ≫ (ordinaryComplexUnit P F c K).f j =
      (ordinaryComplexUnit P F c K).f i ≫ (ordinaryModelComplex P F c 0 K).d i j :=
  (unitModels P F).naturality (K.d i j)

/-- **Naturality in the entire original complex.** The actual units commute
with every complex map $f:K\to L$, including its original term components.

Source: derived here.
-/
@[reassoc]
lemma ordinaryComplexUnit_naturality {K L : HomologicalComplex C c} (f : K ⟶ L) :
    (F.mapHomologicalComplex c).map f ≫ ordinaryComplexUnit P F c L =
      ordinaryComplexUnit P F c K ≫ ((cohomologyModels P F 0).mapHomologicalComplex c).map f :=
  ((unitModels P F).mapHomologicalComplex c).naturality f

/-- **Whole-complex independence of the selected family.** The actual
identity-base comparison from $P$ to $Q$ carries the original complex unit
for $P$ to the original complex unit for $Q$.

Source: derived here.
-/
lemma ordinaryComplexUnit_comparison (K : HomologicalComplex C c) :
    ordinaryComplexUnit P F c K ≫
        ((NatIso.mapHomologicalComplex (cohomologyComparison P Q F 0) c).app K).hom =
      ordinaryComplexUnit Q F c K := by
  ext i
  exact congrArg (fun τ => τ.app (K.X i)) (unitModels_comparison P Q F)

variable (E : D ⥤ A) [E.Additive] [E.PreservesHomology]

/-- **The exact-target chart on the entire model complex.** Prolong the
canonical objectwise homology chart to an isomorphism of the original complexes
of selected models, retaining every actual differential.

Source: derived here.
-/
def ordinaryComplexTargetIso (n : ℕ) (K : HomologicalComplex C c) :
    ordinaryModelComplex P (F ⋙ E) c n K ≅
      (E.mapHomologicalComplex c).obj (ordinaryModelComplex P F c n K) :=
  (NatIso.mapHomologicalComplex (exactTargetIso P F E n) c).app K

@[simp] lemma ordinaryComplexTargetIso_hom_f (n : ℕ) (K : HomologicalComplex C c) (i : I) :
    (ordinaryComplexTargetIso P F c E n K).hom.f i =
      (exactTargetIso P F E n).hom.app (K.X i) := rfl

/-- **Exact target transport of the actual complex unit.** The unit for
$EF$ followed by the complex chart is exactly $E$ applied to the original
unit for $F$, as a morphism of the same original complex.

Source: derived here.
-/
lemma ordinaryComplexUnit_exactTarget (K : HomologicalComplex C c) :
    ordinaryComplexUnit P (F ⋙ E) c K ≫ (ordinaryComplexTargetIso P F c E 0 K).hom =
      (E.mapHomologicalComplex c).map (ordinaryComplexUnit P F c K) := by
  ext i
  exact unitModels_exactTarget_app P F E (K.X i)

/-- **Termwise injective input gives a complex isomorphism.** If every actual
$K^i$ is injective, the original augmentation unit is an isomorphism of
complexes. The hypothesis is termwise injectivity of the original complex.

Source: derived here.
-/
def ordinaryComplexUnitIso (K : HomologicalComplex C c) (hK : ∀ i, Injective (K.X i)) :
    (F.mapHomologicalComplex c).obj K ≅ ordinaryModelComplex P F c 0 K := by
  letI : ∀ i, IsIso ((ordinaryComplexUnit P F c K).f i) := fun i => by
    letI := hK i
    exact unitModels_app_isIso P F (K.X i)
  letI : IsIso (ordinaryComplexUnit P F c K) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (ordinaryComplexUnit P F c K)

@[simp] lemma ordinaryComplexUnitIso_hom (K : HomologicalComplex C c)
    (hK : ∀ i, Injective (K.X i)) :
    (ordinaryComplexUnitIso P F c K hK).hom = ordinaryComplexUnit P F c K := rfl

/-- **Left exact coefficients give the original complex isomorphism.** If $F$
preserves finite limits, the canonical ordinary degree-zero unit is an isomorphism
at every original term, so its prolongation is an isomorphism of complexes.
This hypothesis is left exactness of $F$, independent of injectivity of $K^i$.

Source: derived here.
-/
def ordinaryComplexLeftExactIso [PreservesFiniteLimits F] (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj K ≅ ordinaryModelComplex P F c 0 K := by
  letI : ∀ i, IsIso ((ordinaryComplexUnit P F c K).f i) := fun i => by
    change IsIso (F.toRightDerivedZero.app (K.X i) ≫
      (nativeDerivedIso P F 0).hom.app (K.X i))
    infer_instance
  letI : IsIso (ordinaryComplexUnit P F c K) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (ordinaryComplexUnit P F c K)

@[simp] lemma ordinaryComplexLeftExactIso_hom [PreservesFiniteLimits F]
    (K : HomologicalComplex C c) :
    (ordinaryComplexLeftExactIso P F c K).hom = ordinaryComplexUnit P F c K := rfl

/-- **The left exact chart retains every original cochain map.** The two
complex-level isomorphisms intertwine the mapped original $f:K\to L$ and
the actual chosen degree-zero model map.

Source: derived here.
-/
@[reassoc]
lemma ordinaryComplexLeftExactIso_naturality [PreservesFiniteLimits F]
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    (F.mapHomologicalComplex c).map f ≫ (ordinaryComplexLeftExactIso P F c L).hom =
      (ordinaryComplexLeftExactIso P F c K).hom ≫
        ((cohomologyModels P F 0).mapHomologicalComplex c).map f :=
  ordinaryComplexUnit_naturality P F c f

/-- **The unit chart identifies ordinary complex homology.** Apply the
canonical homology functor to the actual left exact complex-unit isomorphism.
Its underlying map is the homology map of the original complex unit.

Source: derived here.
-/
def ordinaryComplexHomologyIso [PreservesFiniteLimits F]
    (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅
      (ordinaryModelComplex P F c 0 K).homology i :=
  (HomologicalComplex.homologyFunctor D c i).mapIso (ordinaryComplexLeftExactIso P F c K)

@[simp] lemma ordinaryComplexHomologyIso_hom [PreservesFiniteLimits F]
    (K : HomologicalComplex C c) (i : I) :
    (ordinaryComplexHomologyIso P F c K i).hom =
      HomologicalComplex.homologyMap (ordinaryComplexUnit P F c K) i := rfl

end CategoryTheory.InjectiveResolution.Selected
