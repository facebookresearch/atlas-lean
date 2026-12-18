/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeNativeCoefficientRowTransport
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeExactReaderReflection
public import MathlibExtTest.CategoryTheory.Derived.RelativeTensorAcyclicZModEight
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoicePostcomposition

/-!
# Genuine quasi-isomorphism refinements of a nonsplit coefficient row

Use the original acyclic integral eight-complex $A$ and its actual map
$0\to A$, proved to be a quasi-isomorphism. The native localization is at
quasi-isomorphisms of natural-indexed integer cochain complexes.

The original coefficient row is the constant integer eight-row. Native structural
derivability for constant coefficient functors earns their right-derived units.
Both the zero replacement and the actual quasi-isomorphism replacement $0\to A$
give original-row isomorphisms to the same derived coefficient row. That row is
short exact and nonsplit. The original native coefficient choice along this
genuine refinement is the identity on each coefficient module.

Tensoring the derived row with $\operatorname{ZMod}8$ fails short exactness,
and tensoring the actual cochain refinement fails quasi-isomorphism preservation.
These are original nonsplit/nonflat controls, without an expected kernel class,
global K-injective existence or desired comparison-isomorphism premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open MathlibExtTest.RelativeTensorAcyclicZModEight
open scoped ZeroObject TensorProduct

namespace MathlibExtTest.QuasiIsoRefinementExactCoefficientZModEight

/-- **The original complexes have natural cochain degrees and integer module terms.**
This is the native cochain category containing the nonsplit integral eight-complex.

Source: derived here. -/
abbrev complexCategory := CochainComplex (ModuleCat.{0} ℤ) ℕ

/-- **The weak class is the native quasi-isomorphism property on the original complexes.**
No replacement-model equivalence or raw tensor preservation is substituted for it.

Source: derived here. -/
abbrev weakEquivalences := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)

/-- **The original zero-to-acyclic refinement is the actual cochain map.**
Its target is the original square-zero integral eight-complex, and its source is zero.

Source: derived here. -/
def zeroToAcyclic : (0 : complexCategory) ⟶ originalComplex := 0

/-- **The original zero-to-acyclic refinement is a native quasi-isomorphism.**
The existing proof of exactness in every original degree earns this weak-map witness.

Source: derived here. -/
theorem zeroToAcyclic_mem : weakEquivalences zeroToAcyclic := original_zeroMap_quasiIso

private lemma constant_derives (M : ModuleCat.{0} ℤ) :
    (LocalizerMorphism.id weakEquivalences).Derives ((Functor.const complexCategory).obj M) := by
  intro X Y f hf
  change IsIso (𝟙 M)
  infer_instance

private lemma constant_hasRightDerived (M : ModuleCat.{0} ℤ) :
    ((Functor.const complexCategory).obj M).HasRightDerivedFunctor weakEquivalences := by
  letI : ((Functor.const complexCategory).obj M).HasPointwiseRightDerivedFunctor
      weakEquivalences := (constant_derives M).hasPointwiseRightDerivedFunctor
  infer_instance

private abbrev L := weakEquivalences.Q
private abbrev Φ := LocalizerMorphism.id weakEquivalences
private abbrev ω := (Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm

/-- **The original coefficient diagram is the actual constant integer eight-row.**
Its three coefficient functors are constant at $\mathbb Z,\mathbb Z,\operatorname{ZMod}8$.
The original two arrows are multiplication by eight and quotient, as native constant
natural transformations; their original composite is zero.

Source: derived here. -/
def coefficientRow : ShortComplex (complexCategory ⥤ ModuleCat.{0} ℤ) :=
  ShortComplex.mk ((Functor.const complexCategory).map multiplyEight)
    ((Functor.const complexCategory).map quotientEight) (by
      ext K
      exact multiplyEight_comp_quotientEight)

/-- **The actual derived coefficient row is evaluated at the localized zero complex.**
The native pointwise-to-total bridge and structural constant-functor witnesses
earn all three native total right-derived functors. The row uses their actual
derived coefficient maps, without a short-exactness or splitting premise.

Source: derived here. -/
def derivedRowAtZero : ShortComplex (ModuleCat.{0} ℤ) := by
  letI : coefficientRow.X₁.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₂.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₃.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived residue
  exact rightDerivedCoefficientShortComplex L weakEquivalences coefficientRow
    (L.obj (0 : complexCategory))

/-- **The zero replacement gives an earned original-to-derived coefficient-row isomorphism.**
Use the identity original weak map and identity target replacement at the zero complex.
The three relative forward models are earned from the constant coefficient witnesses.

Source: derived here. -/
def zeroReplacementModelIso : originalRow ≅ derivedRowAtZero := by
  letI : coefficientRow.X₁.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₂.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₃.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived residue
  exact relativeDerivedCoefficientRowModelIso Φ L L (𝟭 _) ω coefficientRow Φ
    (constant_derives integers) (constant_derives integers) (constant_derives residue)
    (0 : complexCategory) (𝟙 (0 : complexCategory)) (weakEquivalences.id_mem _)
    (𝟙 (0 : complexCategory)) (weakEquivalences.id_mem _)

/-- **The genuine quasi-isomorphism refinement gives the same actual derived coefficient row.**
Use $u:0\to A$ and $v=1_A$. The original adapted coefficient row at $A$ is
the same constant integer eight-row, and the structural witnesses earn its
actual relative forward isomorphism to the derived row at the localized zero.

Source: derived here. -/
def acyclicRefinementModelIso : originalRow ≅ derivedRowAtZero := by
  letI : coefficientRow.X₁.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₂.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived integers
  letI : coefficientRow.X₃.HasRightDerivedFunctor weakEquivalences :=
    constant_hasRightDerived residue
  exact relativeDerivedCoefficientRowModelIso Φ L L (𝟭 _) ω coefficientRow Φ
    (constant_derives integers) (constant_derives integers) (constant_derives residue)
    originalComplex zeroToAcyclic zeroToAcyclic_mem (𝟙 originalComplex)
    (weakEquivalences.id_mem _)

/-- **The actual derived coefficient row is short exact.**
The zero replacement's earned row isomorphism transports the original integer
eight-row short exactness. No expected derived exactness is assumed.

Source: derived here. -/
theorem derivedRowAtZero_shortExact : derivedRowAtZero.ShortExact :=
  ShortComplex.shortExact_of_iso zeroReplacementModelIso originalRow_shortExact

/-- **The actual derived coefficient row remains nonsplit.**
A splitting would transport through the actual row isomorphism to a splitting
of the original integer eight-row, contradicting its proved lack of a quotient section.

Source: derived here. -/
theorem derivedRowAtZero_not_split : ¬ Nonempty derivedRowAtZero.Splitting := by
  rintro ⟨s⟩
  exact originalRow_not_split ⟨s.ofIso zeroReplacementModelIso.symm⟩

/-- **The native original coefficient choice along the actual refinement is an earned isomorphism.**
For every coefficient module $M$, use the constant coefficient functor and
the native choice between the identity zero replacement and $0\to A$.
This is a concrete original-unit choice, without an expected choice-isomorphism input.

Source: derived here. -/
def originalCoefficientChoice (M : ModuleCat.{0} ℤ) : M ≅ M := by
  exact totalRightDerivedResolutionChoiceIso Φ ((Functor.const complexCategory).obj M) L
    (constant_derives M) (0 : complexCategory) originalComplex
    (𝟙 (0 : complexCategory)) (weakEquivalences.id_mem _) zeroToAcyclic zeroToAcyclic_mem

/-- **The genuine original quasi-isomorphism refinement acts identically on constant coefficients.**
The actual cochain map $0\to A$ is a localized lift between the two replacements.
The published native original-unit reader identifies the choice component with
the constant coefficient map, which is the identity of $M$.

Source: derived here. -/
theorem originalCoefficientChoice_hom_identity (M : ModuleCat.{0} ℤ) :
    (originalCoefficientChoice M).hom = 𝟙 M := by
  have hs := totalRightDerivedResolutionChoiceIso_hom_eq_map_of_localized_lift Φ
    ((Functor.const complexCategory).obj M) L (constant_derives M)
    (0 : complexCategory) originalComplex (𝟙 (0 : complexCategory))
    (weakEquivalences.id_mem _) zeroToAcyclic zeroToAcyclic_mem zeroToAcyclic
    (by simp only [Functor.map_id, Category.id_comp])
  exact hs

/-- **The nonflat tensor reader has its actual native original coefficient choice.**
Postcompose the original constant coefficient functor with the native tensor
reader and use the same identity and actual quasi-isomorphism replacements.
Structural derivability after the reader is earned from the original witness.

Source: derived here. -/
def tensorCoefficientChoice (M : ModuleCat.{0} ℤ) : tensorEight.obj M ≅ tensorEight.obj M := by
  exact totalRightDerivedResolutionChoiceIso Φ
    ((Functor.const complexCategory).obj M ⋙ tensorEight) L
    ((constant_derives M).postcompose tensorEight) (0 : complexCategory) originalComplex
    (𝟙 (0 : complexCategory)) (weakEquivalences.id_mem _) zeroToAcyclic zeroToAcyclic_mem

/-- **The actual nonflat reader preserves the native original replacement choice.**
Tensoring the original coefficient choice equals the native choice for the
postread coefficient functor. This uses the published original-unit postcomposition
reader, without asserting raw cochain quasi-isomorphism preservation or exactness.

Source: derived here. -/
theorem tensorCoefficientChoice_original_reader (M : ModuleCat.{0} ℤ) :
    tensorEight.map (originalCoefficientChoice M).hom = (tensorCoefficientChoice M).hom := by
  exact totalRightDerivedResolutionChoiceIso_map_postcomposition Φ
    ((Functor.const complexCategory).obj M) L (constant_derives M) tensorEight
    (0 : complexCategory) originalComplex (𝟙 (0 : complexCategory)) (weakEquivalences.id_mem _)
    zeroToAcyclic zeroToAcyclic_mem

/-- **The actual tensor coefficient choice remains the identity along the genuine refinement.**
The original choice is the identity and the nonflat reader maps that actual
identity to the identity. This control concerns original model choices, whereas
the raw tensor refinement and tensor short-exact row fail as proved below.

Source: derived here. -/
theorem tensorCoefficientChoice_hom_identity (M : ModuleCat.{0} ℤ) :
    (tensorCoefficientChoice M).hom = 𝟙 (tensorEight.obj M) := by
  rw [← tensorCoefficientChoice_original_reader, originalCoefficientChoice_hom_identity,
    Functor.map_id]

private lemma tensor_original_row_not_shortExact : ¬ (originalRow.map tensorEight).ShortExact := by
  intro hs
  have hm : Mono (tensorEight.map multiplyEight) := hs.mono_f
  rw [tensor_multiplyEight_zero] at hm
  have hi : Function.Injective (0 : tensorEight.obj integers ⟶ tensorEight.obj integers) :=
    (ModuleCat.mono_iff_injective _).1 hm
  have hzero : (λ_ residue).inv (1 : ZMod 8) = 0 := hi (by simp only [map_zero])
  have h10 : (1 : ZMod 8) = 0 := by
    simpa using congrArg (fun x => (λ_ residue).hom x) hzero
  exact (by decide : (1 : ZMod 8) ≠ 0) h10

/-- **The nonflat tensor reader fails short exactness of the actual derived coefficient row.**
The native tensor image of the original first arrow is zero on a nonzero tensor
module. Mapping the earned original-to-derived row isomorphism transports this
actual failure to the tensor image of the derived row.

Source: derived here. -/
theorem tensor_derivedRowAtZero_not_shortExact :
    ¬ (derivedRowAtZero.map tensorEight).ShortExact := by
  intro hs
  let e := tensorEight.mapShortComplex.mapIso zeroReplacementModelIso
  exact tensor_original_row_not_shortExact (ShortComplex.shortExact_of_iso e.symm hs)

/-- **The same genuine refinement fails raw tensor quasi-isomorphism preservation.**
The actual refinement $0\to A$ used above has the previously earned nonzero
degree-zero tensor homology class. This rules out treating raw tensoring as
the localizer morphism for the refinement.

Source: derived here. -/
theorem tensor_zeroToAcyclic_not_quasiIso : ¬ QuasiIso (rawTensor.map zeroToAcyclic) :=
  rawTensor_zeroMap_not_quasiIso

end MathlibExtTest.QuasiIsoRefinementExactCoefficientZModEight
