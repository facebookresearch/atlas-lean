/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductPrefixCoefficients
public import MathlibExtTest.Algebra.Homology.CountableTriangularZModSix
public import MathlibExtTest.Algebra.Homology.IntegerTriangularZModSixCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public meta import Mathlib.Tactic.NormNum

/-!
# Original product tuples in native prefix coimages and tails

The coefficient diagram sends an integer module to its actual countable
product complex with zero differential. The nonflat module ℤ/6 supplies two
original tuples before any quotient: coordinate 0 gives a prefix coimage
class, and coordinate 1 gives a native tail kernel class.

The original inclusion and quotient-comparison projections read both classes
as 1. The actual coefficient-two map sends each readout to 2. It kills the
nonzero threefold classes, so the induced kernel/coimage maps are noninvertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.ProductPrefixZModSixCoefficients

open CountableTriangularZModSix

local notation "C" => ModuleCat.{0} ℤ

/-- The actual zero-differential countable product complex of a coefficient module. -/
def productComplex (M : C) : CochainComplex C ℤ where
  X _ := ∏ᶜ (fun _ : ℕ => M)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [comp_zero]

/-- Coefficient morphisms act on the original product complex in each coordinate. -/
def products : C ⥤ CochainComplex C ℤ where
  obj M := productComplex M
  map f :=
    { f := fun _ => Pi.map (fun _ : ℕ => f)
      comm' := fun _ _ _ => by simp only [productComplex, comp_zero, zero_comp] }
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro i
    exact Pi.map_id
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (Pi.map_comp_map (fun _ : ℕ => f) (fun _ : ℕ => g)).symm

/-- The original coordinate action is additive on arbitrary coefficient morphisms. -/
instance products_additive : products.Additive where
  map_add {M L f g} := by
    apply HomologicalComplex.hom_ext
    intro i
    change Pi.map (fun _ : ℕ => f + g) =
      Pi.map (fun _ : ℕ => f) + Pi.map (fun _ : ℕ => g)
    apply Pi.hom_ext
    intro n
    simp only [Preadditive.add_comp, Pi.map_π, Preadditive.comp_add]

/-- The original coefficient family functor repeats each module in all product coordinates. -/
def coordinates : C ⥤ (ℤ → ℕ → C) :=
  Functor.pi' fun _ : ℤ => Functor.pi' fun _ : ℕ => 𝟭 C

/-- Each original complex object has its literal product coordinate chart. -/
def charts (M : C) (i : ℤ) : (products.obj M).X i ≅ ∏ᶜ coordinates.obj M i := Iso.refl _
/-- The actual diagonal differential entries of the zero-differential product complex. -/
def rowDiagonal (M : C) (i j : ℤ) (n : ℕ) :
    coordinates.obj M i n ⟶ coordinates.obj M j n := 0
/-- The actual earlier-row differential entries of the same product complex. -/
def rowEarlier (M : C) (i j : ℤ) (n : ℕ) (k : Fin n) :
    coordinates.obj M i k.val ⟶ coordinates.obj M j n := 0

/-- The original differentials satisfy their genuine finite-row coordinate formulas. -/
theorem rows (M : C) (i j : ℤ) (n : ℕ) :
    (products.obj M).d i j ≫ (charts M j).hom ≫ Pi.π (coordinates.obj M j) n =
      (charts M i).hom ≫ (Pi.π (coordinates.obj M i) n ≫ rowDiagonal M i j n +
        ∑ k : Fin n, Pi.π (coordinates.obj M i) k.val ≫ rowEarlier M i j n k) := by
  simp only [products, productComplex, charts, rowDiagonal, rowEarlier, Iso.refl_hom,
    comp_zero, zero_comp, Finset.sum_const_zero, add_zero]

/-- The original product projections commute with every coefficient morphism. -/
theorem coefficient_rows {M L : C} (f : M ⟶ L) (i : ℤ) (n : ℕ) :
    (products.map f).f i ≫ (charts L i).hom ≫ Pi.π (coordinates.obj L i) n =
      (charts M i).hom ≫ Pi.π (coordinates.obj M i) n ≫ coordinates.map f i n := by
  change Pi.map (fun _ : ℕ => f) ≫ (𝟙 _) ≫ Pi.π (fun _ : ℕ => L) n =
    (𝟙 _) ≫ Pi.π (fun _ : ℕ => M) n ≫ f
  simp only [Category.id_comp, Pi.map_π]

local notation "PF" => countableProductPrefixCoefficientFunctor products coordinates charts
  rowDiagonal rowEarlier rows coefficient_rows 1
local notation "TF" => countableProductTailCoefficientFunctor products coordinates charts
  rowDiagonal rowEarlier rows coefficient_rows 1
local notation "CF" => countableProductCoimageCoefficientFunctor products coordinates charts
  rowDiagonal rowEarlier rows coefficient_rows 1
local notation "p" => countableProductPrefixProjection (products.obj coefficient)
  (coordinates.obj coefficient) (charts coefficient) (rowDiagonal coefficient)
  (rowEarlier coefficient) (rows coefficient) 1
local notation "Q" => countableProductPrefixQuotientIso (products.obj coefficient)
  (coordinates.obj coefficient) (charts coefficient) (rowDiagonal coefficient)
  (rowEarlier coefficient) (rows coefficient) 1

/-- The original nonflat coefficient complex has zero differential in every integer degree. -/
def coefficientComplex : CochainComplex C ℤ where
  X _ := coefficient
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [comp_zero]

/-- The original product tuple supported at coordinate `r`. -/
def tupleAt (r : ℕ) : coefficient ⟶ P := Pi.lift fun n => if n = r then 𝟙 coefficient else 0

/-- Every original product projection computes the supported coefficient tuple. -/
@[reassoc]
theorem tupleAt_π (r n : ℕ) : tupleAt r ≫ Pi.π family n =
    if n = r then 𝟙 coefficient else 0 := Pi.lift_comp_π _ _

/-- The coordinate-one tuple is a genuine morphism of the original complexes. -/
def tailTuple : coefficientComplex ⟶ products.obj coefficient where
  f _ := tupleAt 1
  comm' _ _ _ := by simp only [products, productComplex, coefficientComplex, comp_zero, zero_comp]

/-- The coordinate-one tuple lies in the kernel of the coordinate-zero prefix projection. -/
theorem tailTuple_prefix_zero : tailTuple ≫ p = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply Pi.hom_ext
  intro k
  have hk : k.val = 0 := Nat.eq_zero_of_lt_one k.isLt
  simp only [HomologicalComplex.comp_f, tailTuple, countableProductPrefixProjection_f,
    charts, Iso.refl_hom, Pi.finitePrefixProjection, Category.assoc,
    Pi.map'_comp_π, Category.comp_id, tupleAt_π, hk, if_neg (by decide : (0 : ℕ) ≠ 1), zero_comp]

/-- Native kernel universality lifts the original tuple before any coefficient comparison. -/
def tailLift : coefficientComplex ⟶ kernel p := kernel.lift p tailTuple tailTuple_prefix_zero
/-- The original class1 is evaluated only after its native kernel lift. -/
def tailClass : (kernel p).X 0 := tailLift.f 0 (1 : ZMod 6)
/-- The tail reader is the original kernel inclusion followed by its coordinate-one projection. -/
def tailReader : (kernel p).X 0 ⟶ coefficient := (kernel.ι p).f 0 ≫ Pi.π family 1

/-- The original inclusion/projection reads the native tail class as 1. -/
theorem tailReader_class : tailReader tailClass = 1 := by
  have hp := congrArg (fun f : coefficientComplex ⟶ products.obj coefficient => f.f 0)
    (kernel.lift_ι p tailTuple tailTuple_prefix_zero)
  have hr := congrArg (fun f => f ≫ Pi.π family 1) hp
  have he := congrArg (fun f : coefficient ⟶ coefficient => f (1 : ZMod 6)) hr
  simpa only [tailReader, tailClass, Category.assoc, tailTuple, tupleAt_π, if_pos rfl] using he

/-- The original coordinate-zero tuple enters the native coimage through its quotient projection. -/
def quotientClass : (cokernel (kernel.ι p)).X 0 :=
  (cokernel.π (kernel.ι p)).f 0 (tupleAt 0 (1 : ZMod 6))
/-- The quotient reader is the actual coimage-prefix comparison and first product projection. -/
def quotientReader : (cokernel (kernel.ι p)).X 0 ⟶ coefficient :=
  Q.hom.f 0 ≫ Pi.π (fun k : Fin 1 => family k.val) ⟨0, by decide⟩

/-- The original quotient comparison reads the native coimage class as 1. -/
theorem quotientReader_class : quotientReader quotientClass = 1 := by
  have hp := countableProductPrefixQuotientIso_π_hom (products.obj coefficient)
    (coordinates.obj coefficient) (charts coefficient) (rowDiagonal coefficient)
    (rowEarlier coefficient) (rows coefficient) 1
  have hf := congrArg (fun f : products.obj coefficient ⟶ PF.obj coefficient => f.f 0) hp
  have hr := congrArg (fun f => tupleAt 0 ≫ f ≫
    Pi.π (fun k : Fin 1 => family k.val) ⟨0, by decide⟩) hf
  have he := congrArg (fun f : coefficient ⟶ coefficient => f (1 : ZMod 6)) hr
  simpa only [quotientReader, quotientClass, Category.assoc, countableProductPrefixProjection_f,
    charts, Iso.refl_hom, Pi.finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, tupleAt_π, if_pos rfl] using he

/-- The actual noninvertible coefficient-two module morphism. -/
def double : coefficient ⟶ coefficient := (2 : ℕ) • 𝟙 _

/-- The original product complex carries coefficient two as scalar two. -/
theorem products_map_double : products.map double = (2 : ℕ) • 𝟙 (products.obj coefficient) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply Pi.hom_ext
  intro n
  simp only [products, double, Pi.map_π, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The original kernel inclusion identifies its coefficient map with scalar two. -/
theorem tail_map_double : TF.map double = (2 : ℕ) • 𝟙 (kernel p) := by
  apply (cancel_mono (kernel.ι p)).1
  rw [countableProductTailCoefficientFunctor_map_ι, products_map_double]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The original quotient projection identifies its coefficient map with scalar two. -/
theorem quotient_map_double : CF.map double = (2 : ℕ) • 𝟙 (cokernel (kernel.ι p)) := by
  apply (cancel_epi (cokernel.π (kernel.ι p))).1
  rw [countableProductCoimageCoefficientFunctor_map_π, products_map_double]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The same original tail class under the actual coefficient map. -/
def doubledTailClass : (kernel p).X 0 := (TF.map double).f 0 tailClass
/-- The same original coimage class under the actual coefficient map. -/
def doubledQuotientClass : (cokernel (kernel.ι p)).X 0 := (CF.map double).f 0 quotientClass

/-- The original tail reader gives 2 after the actual coefficient map. -/
theorem doubledTail_read : tailReader doubledTailClass = 2 := by
  rw [doubledTailClass, tail_map_double]
  change tailReader ((2 : ℕ) • tailClass) = 2
  rw [map_nsmul, tailReader_class]
  norm_num [nsmul_eq_mul]

/-- The original quotient reader gives 2 after the actual coefficient map. -/
theorem doubledQuotient_read : quotientReader doubledQuotientClass = 2 := by
  rw [doubledQuotientClass, quotient_map_double]
  change quotientReader ((2 : ℕ) • quotientClass) = 2
  rw [map_nsmul, quotientReader_class]
  norm_num [nsmul_eq_mul]

/-- Two original coefficient maps compose on the same tail tuple, with reader 4. -/
theorem tail_coefficient_composition_read :
    tailReader ((TF.map (double ≫ double)).f 0 tailClass) = 4 := by
  rw [TF.map_comp, HomologicalComplex.comp_f, tail_map_double]
  change tailReader ((2 : ℕ) • ((2 : ℕ) • tailClass)) = 4
  rw [map_nsmul, map_nsmul, tailReader_class]
  norm_num [nsmul_eq_mul]

/-- Two original coefficient maps compose on the same quotient tuple, with reader 4. -/
theorem quotient_coefficient_composition_read :
    quotientReader ((CF.map (double ≫ double)).f 0 quotientClass) = 4 := by
  rw [CF.map_comp, HomologicalComplex.comp_f, quotient_map_double]
  change quotientReader ((2 : ℕ) • ((2 : ℕ) • quotientClass)) = 4
  rw [map_nsmul, map_nsmul, quotientReader_class]
  norm_num [nsmul_eq_mul]

/-- The original tail class retains the same source six-torsion relation. -/
theorem tailClass_six_zero : (6 : ℕ) • tailClass = 0 := by
  change (6 : ℕ) • tailLift.f 0 (1 : ZMod 6) = 0
  rw [← map_nsmul]
  norm_num [nsmul_eq_mul]

/-- The original coimage class retains the same source six-torsion relation. -/
theorem quotientClass_six_zero : (6 : ℕ) • quotientClass = 0 := by
  change (6 : ℕ) • (cokernel.π (kernel.ι p)).f 0 (tupleAt 0 (1 : ZMod 6)) = 0
  rw [← map_nsmul, ← map_nsmul]
  norm_num [nsmul_eq_mul]

/-- The original tail class multiplied by three is nonzero under the inclusion reader. -/
theorem threeTail_nonzero : (3 : ℕ) • tailClass ≠ 0 := by
  intro hz
  have hr := congrArg tailReader hz
  rw [map_nsmul, tailReader_class, map_zero] at hr
  norm_num [nsmul_eq_mul] at hr

/-- The original coimage class multiplied by three is nonzero under the quotient reader. -/
theorem threeQuotient_nonzero : (3 : ℕ) • quotientClass ≠ 0 := by
  intro hz
  have hr := congrArg quotientReader hz
  rw [map_nsmul, quotientReader_class, map_zero] at hr
  norm_num [nsmul_eq_mul] at hr

/-- The actual coefficient-two map kills the original nonzero threefold tail class. -/
theorem tail_double_kills_three : (TF.map double).f 0 ((3 : ℕ) • tailClass) = 0 := by
  rw [tail_map_double]
  change (2 : ℕ) • ((3 : ℕ) • tailClass) = 0
  simpa only [smul_smul] using tailClass_six_zero

/-- The actual coefficient-two map kills the original nonzero threefold coimage class. -/
theorem quotient_double_kills_three : (CF.map double).f 0 ((3 : ℕ) • quotientClass) = 0 := by
  rw [quotient_map_double]
  change (2 : ℕ) • ((3 : ℕ) • quotientClass) = 0
  simpa only [smul_smul] using quotientClass_six_zero

/-- The original tail class is nonzero before coefficient transport. -/
theorem tailClass_ne_zero : tailClass ≠ 0 := by
  intro hz
  have hr := tailReader_class
  rw [hz, map_zero] at hr
  exact (by decide : (1 : ZMod 6) ≠ 0) hr.symm

/-- The original quotient class is nonzero before coefficient transport. -/
theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro hz
  have hr := quotientReader_class
  rw [hz, map_zero] at hr
  exact (by decide : (1 : ZMod 6) ≠ 0) hr.symm

/-- The actual tail coefficient component is nonmonic on the original class. -/
theorem tail_double_component_not_mono : ¬ Mono ((TF.map double).f 0) := by
  intro hm
  letI := hm
  have hi := (ModuleCat.mono_iff_injective ((TF.map double).f 0)).mp inferInstance
  exact threeTail_nonzero (hi (by simpa only [map_zero] using tail_double_kills_three))

/-- The actual coimage coefficient component is nonmonic on the original class. -/
theorem quotient_double_component_not_mono : ¬ Mono ((CF.map double).f 0) := by
  intro hm
  letI := hm
  have hi := (ModuleCat.mono_iff_injective ((CF.map double).f 0)).mp inferInstance
  exact threeQuotient_nonzero (hi (by simpa only [map_zero] using quotient_double_kills_three))

/-- The full native tail coefficient map is noninvertible. -/
theorem tail_double_not_isIso : ¬ IsIso (TF.map double) := by
  intro hi
  letI := hi
  letI : IsIso ((TF.map double).f 0) := by
    change IsIso (HomologicalComplex.Hom.isoApp (asIso (TF.map double)) 0).hom
    infer_instance
  exact tail_double_component_not_mono inferInstance

/-- The full native coimage coefficient map is noninvertible. -/
theorem quotient_double_not_isIso : ¬ IsIso (CF.map double) := by
  intro hi
  letI := hi
  letI : IsIso ((CF.map double).f 0) := by
    change IsIso (HomologicalComplex.Hom.isoApp (asIso (CF.map double)) 0).hom
    infer_instance
  exact quotient_double_component_not_mono inferInstance

local notation "OJ" => IntegerTriangularZModSixCoefficients.originalChart
local notation "OU" => IntegerTriangularZModSixCoefficients.originalOnes
local notation "O2" => IntegerTriangularZModSixCoefficients.coefficientTwo

/-- The original full-integer tuple, before quotienting and coefficient comparison. -/
def originalTuple : P := OJ.hom (OU (1 : ℤ))

/-- The actual original coordinate chart identifies the tuple with the original all-ones input. -/
theorem originalTuple_eq : originalTuple = allOnes (1 : ℤ) :=
  congrArg (fun f : integers ⟶ P => f (1 : ℤ))
    IntegerTriangularZModSixCoefficients.originalOnes_chart

/-- The original tuple enters the native prefix coimage through its original projection. -/
def originalTupleQuotient : (cokernel (kernel.ι p)).X 0 :=
  (cokernel.π (kernel.ι p)).f 0 originalTuple

/-- The original native quotient comparison reads this tuple as 1. -/
theorem originalTupleQuotient_read : quotientReader originalTupleQuotient = 1 := by
  have hp := countableProductPrefixQuotientIso_π_hom (products.obj coefficient)
    (coordinates.obj coefficient) (charts coefficient) (rowDiagonal coefficient)
    (rowEarlier coefficient) (rows coefficient) 1
  have hf := congrArg (fun f : products.obj coefficient ⟶ PF.obj coefficient => f.f 0) hp
  have hr := congrArg (fun f => f ≫ Pi.π (fun k : Fin 1 => family k.val) ⟨0, by decide⟩) hf
  have hm := congrArg (fun f : P ⟶ coefficient => allOnes ≫ f) hr
  have he := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hm
  simpa only [originalTupleQuotient, originalTuple_eq, quotientReader, Category.assoc,
    countableProductPrefixProjection_f, charts, Iso.refl_hom, Pi.finitePrefixProjection,
    Pi.map'_comp_π, Category.comp_id, allOnes_π, unitCoefficient_apply] using he

/-- The original coefficient-two map acts on the full tuple before its chart and quotient. -/
def originalChangedTuple : P := OJ.hom (O2 (OU (1 : ℤ)))

/-- The original integer coefficient formula gives the actual changed tuple. -/
theorem originalChangedTuple_eq : originalChangedTuple = (2 : ℕ) • originalTuple := by
  rw [originalChangedTuple, IntegerTriangularZModSixCoefficients.coefficientTwo_eq_scalar]
  change OJ.hom ((2 : ℕ) • OU (1 : ℤ)) = (2 : ℕ) • originalTuple
  rw [map_nsmul]

/-- The changed original tuple is projected by the same original quotient map. -/
def originalChangedTupleQuotient : (cokernel (kernel.ι p)).X 0 :=
  (cokernel.π (kernel.ι p)).f 0 originalChangedTuple

/-- Original coefficient action before quotienting equals the actual coimage coefficient map. -/
theorem originalChangedTupleQuotient_eq :
    originalChangedTupleQuotient = (CF.map double).f 0 originalTupleQuotient := by
  rw [originalChangedTupleQuotient, originalChangedTuple_eq, quotient_map_double]
  change (cokernel.π (kernel.ι p)).f 0 ((2 : ℕ) • originalTuple) =
    (2 : ℕ) • originalTupleQuotient
  rw [map_nsmul]

/-- The changed original tuple has reader2 under the same native quotient comparison. -/
theorem originalChangedTupleQuotient_read : quotientReader originalChangedTupleQuotient = 2 := by
  rw [originalChangedTupleQuotient_eq, quotient_map_double]
  change quotientReader ((2 : ℕ) • originalTupleQuotient) = 2
  rw [map_nsmul, originalTupleQuotient_read]
  norm_num [nsmul_eq_mul]

/-- Every natural scalar acts on the same original tail tuple through the native kernel map. -/
theorem tail_scalar_original (n : ℕ) :
    (TF.map (n • 𝟙 coefficient)).f 0 tailClass = n • tailClass := by
  rw [TF.map_nsmul, TF.map_id]
  rfl

/-- Every natural scalar can act before the original tuple enters its native coimage. -/
theorem quotient_scalar_original (n : ℕ) :
    (CF.map (n • 𝟙 coefficient)).f 0 originalTupleQuotient =
      (cokernel.π (kernel.ι p)).f 0 (n • originalTuple) := by
  rw [CF.map_nsmul, CF.map_id]
  change n • (cokernel.π (kernel.ι p)).f 0 originalTuple =
    (cokernel.π (kernel.ι p)).f 0 (n • originalTuple)
  exact (map_nsmul _ _ _).symm

end MathlibExtTest.ProductPrefixZModSixCoefficients
