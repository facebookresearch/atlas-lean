/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinExact
public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingBComplex
public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingTransformations
public import Mathlib.Algebra.Polynomial.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# A genuine nonsplit mixed Bockstein and its sign

The coefficient sequence is multiplication by three and reduction modulo
three. The degree-two right class lifts to the integer four-coordinate
complex, and its divided boundary has degree-one readout one. Applying B
after the Bockstein has readout two modulo three; applying B before the
next Bockstein has readout one. Both are nonzero, so the minus sign is
detected by actual native homology classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MixedComplex.NonsplitConnecting MixedComplex.BocksteinModel
open scoped TensorProduct ModuleCat.ChangeOfRings

namespace MathlibExtTest.NonsplitBockstein

private abbrev L := complex integers
private abbrev R := complex modThree
private abbrev S := bocksteinSequence
private abbrev hS := bocksteinSequence_shortExact
private abbrev δ (n : ℕ) := connecting S hS n

private theorem right_d_zero (i j : ℕ) : R.d i j = 0 := by
  by_cases h : j + 1 = i
  · subst i
    rw [complex_d]
    cases j with
    | zero => simp [differential]
    | succ j =>
      cases j with
      | zero =>
        apply ModuleCat.hom_ext
        ext p <;> norm_num [differential, projection, zsmul_eq_mul]
      | succ j =>
        apply ModuleCat.hom_ext
        ext p <;> norm_num [differential, N, zsmul_eq_mul]
  · exact R.shape i j h

/-- An actual degree-two right cycle, defined before its connecting class. -/
private def rightCycle2 : integers ⟶ R.X 2 := ModuleCat.ofHom
  { toFun z := ((0, 0), (0, (z : ZMod 3)))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul, zsmul_eq_mul] }

private theorem rightCycle2_isCycle : rightCycle2 ≫ R.d 2 1 = 0 := by
  rw [right_d_zero, comp_zero]

/-- The explicit integral lift of the right cycle. -/
private def middleLift2 : integers ⟶ L.X 2 := ModuleCat.ofHom
  { toFun z := ((0, 0), (0, z))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul] }

/-- The actual divided boundary, in the degree-one kernel-coordinate pair. -/
private def dividedBoundary1 : integers ⟶ L.X 1 := ModuleCat.ofHom
  { toFun z := (0, z)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul] }

private theorem dividedBoundary1_isCycle : dividedBoundary1 ≫ L.d 1 0 = 0 := by
  rw [complex_d]
  simp [differential]

private theorem middleLift2_projection :
    middleLift2 ≫ S.g.underlying.f 2 = rightCycle2 := by
  apply ModuleCat.hom_ext
  ext z <;> rfl

private theorem middleLift2_boundary :
    dividedBoundary1 ≫ S.f.underlying.f 1 = middleLift2 ≫ L.d 2 1 := by
  rw [complex_d]
  apply ModuleCat.hom_ext
  ext z <;> simp [dividedBoundary1, middleLift2, coefficientComponent,
    multiplyThree, differential, projection, smul_eq_mul]

/-- The actual degree-two right class. -/
private def rightClass2 : integers ⟶ R.homology 2 :=
  cycleClass R 2 rightCycle2 rightCycle2_isCycle

private theorem bockstein_class : rightClass2 ≫ δ 1 =
    cycleClass L 1 dividedBoundary1 dividedBoundary1_isCycle :=
  connecting_cycleClass S hS 1 rightCycle2 rightCycle2_isCycle middleLift2
    middleLift2_projection dividedBoundary1 middleLift2_boundary dividedBoundary1_isCycle

/-- The raw degree-one quotient reader. -/
private def rawRead1 : L.X 1 ⟶ modThree := ModuleCat.ofHom
  { toFun p := (p.2 : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

private theorem rawRead1_boundary : L.d 2 1 ≫ rawRead1 = 0 := by
  rw [complex_d]
  apply ModuleCat.hom_ext
  ext p
  norm_num [differential, projection, rawRead1, smul_eq_mul]

/-- The actual degree-two quotient reader on the first vertical coordinate. -/
private def rawRead2 : L.X 2 ⟶ modThree := ModuleCat.ofHom
  { toFun p := (p.1.1 : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

private theorem rawRead2_boundary : L.d 3 2 ≫ rawRead2 = 0 := by
  rw [complex_d]
  apply ModuleCat.hom_ext
  ext p
  norm_num [differential, N, rawRead2, smul_eq_mul]

private def read1 : L.homology 1 ⟶ modThree := classReadout L 1 rawRead1 rawRead1_boundary
private def read2 : L.homology 2 ⟶ modThree := classReadout L 2 rawRead2 rawRead2_boundary

private theorem bockstein_class_read : rightClass2 ≫ δ 1 ≫ read1 = reduction := by
  rw [← Category.assoc, bockstein_class]
  dsimp only [read1]
  rw [cycleClass_readout]
  apply ModuleCat.hom_ext
  ext z
  rfl

/-- The raw B image of the integral divided boundary. -/
private abbrev leftB := dividedBoundary1 ≫ (mixed integers).B 1

private theorem leftB_isCycle : leftB ≫ L.d 2 1 = 0 :=
  cycle_B_isCycle (mixed integers) 1 dividedBoundary1 dividedBoundary1_isCycle

private theorem bockstein_B_read :
    rightClass2 ≫ δ 1 ≫ (mixed integers).homologyB 1 ≫ read2 = -reduction := by
  have h := cycleClass_homologyB (mixed integers) 1 dividedBoundary1 dividedBoundary1_isCycle
  rw [← Category.assoc rightClass2 (δ 1), bockstein_class]
  rw [reassoc_of% h]
  dsimp only [read2]
  rw [cycleClass_readout]
  apply ModuleCat.hom_ext
  ext z
  simp [dividedBoundary1, operator, τ, rawRead2, reduction, smul_eq_mul]

/-- The actual right B image whose next Bockstein is compared. -/
private abbrev rightCycle3 := rightCycle2 ≫ (mixed modThree).B 2

private theorem rightCycle3_isCycle : rightCycle3 ≫ R.d 3 2 = 0 :=
  cycle_B_isCycle (mixed modThree) 2 rightCycle2 rightCycle2_isCycle

private abbrev middleLift3 := middleLift2 ≫ (mixed integers).B 2

/-- The degree-two divided boundary of the actual B image. -/
private def dividedBoundary2 : integers ⟶ L.X 2 := ModuleCat.ofHom
  { toFun z := ((z, 0), (0, 0))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul] }

private theorem dividedBoundary2_isCycle : dividedBoundary2 ≫ L.d 2 1 = 0 := by
  rw [complex_d]
  apply ModuleCat.hom_ext
  ext z <;> simp [dividedBoundary2, differential, projection]

private theorem middleLift3_projection :
    middleLift3 ≫ S.g.underlying.f 3 = rightCycle3 := by
  change (middleLift2 ≫ (mixed integers).B 2) ≫ (coefficientMap reduction).underlying.f 3 =
    rightCycle2 ≫ (mixed modThree).B 2
  rw [Category.assoc, ← (coefficientMap reduction).comm_B 2,
    ← Category.assoc, middleLift2_projection]

private theorem middleLift3_boundary :
    dividedBoundary2 ≫ S.f.underlying.f 2 = middleLift3 ≫ L.d 3 2 := by
  rw [complex_d]
  apply ModuleCat.hom_ext
  ext z <;> simp [dividedBoundary2, middleLift2, operator, coefficientComponent,
    multiplyThree, differential, Q, N, smul_eq_mul]

private theorem B_bockstein_class :
    cycleClass R 3 rightCycle3 rightCycle3_isCycle ≫ δ 2 =
      cycleClass L 2 dividedBoundary2 dividedBoundary2_isCycle :=
  connecting_cycleClass S hS 2 rightCycle3 rightCycle3_isCycle middleLift3
    middleLift3_projection dividedBoundary2 middleLift3_boundary dividedBoundary2_isCycle

private theorem B_bockstein_read :
    rightClass2 ≫ (mixed modThree).homologyB 2 ≫ δ 2 ≫ read2 = reduction := by
  have h := cycleClass_homologyB (mixed modThree) 2 rightCycle2 rightCycle2_isCycle
  dsimp only [rightClass2]
  rw [reassoc_of% h, reassoc_of% B_bockstein_class]
  dsimp only [read2]
  rw [cycleClass_readout]
  apply ModuleCat.hom_ext
  ext z
  rfl

private abbrev rightUnit := rightClass2.hom (1 : ℤ)
private abbrev bocksteinUnit := (δ 1).hom rightUnit
private abbrev B_after_unit := ((mixed integers).homologyB 1).hom bocksteinUnit
private abbrev B_before_unit := (δ 2).hom (((mixed modThree).homologyB 2).hom rightUnit)

private theorem bockstein_unit_read : read1.hom bocksteinUnit = 1 := by
  change (rightClass2 ≫ δ 1 ≫ read1).hom (1 : ℤ) = 1
  rw [bockstein_class_read]
  norm_num [reduction]

private theorem B_after_unit_read : read2.hom B_after_unit = 2 := by
  change (rightClass2 ≫ δ 1 ≫ (mixed integers).homologyB 1 ≫ read2).hom (1 : ℤ) = 2
  rw [bockstein_B_read]
  norm_num [reduction]

private theorem B_before_unit_read : read2.hom B_before_unit = 1 := by
  change (rightClass2 ≫ (mixed modThree).homologyB 2 ≫ δ 2 ≫ read2).hom (1 : ℤ) = 1
  rw [B_bockstein_read]
  norm_num [reduction]

private theorem rightUnit_nonzero : rightUnit ≠ 0 := by
  intro h
  have hr := bockstein_unit_read
  rw [h, map_zero, map_zero] at hr
  norm_num at hr

private theorem bocksteinUnit_nonzero : bocksteinUnit ≠ 0 := by
  intro h
  have hr := bockstein_unit_read
  rw [h, map_zero] at hr
  norm_num at hr

private theorem B_after_unit_nonzero : B_after_unit ≠ 0 := by
  intro h
  have hr := B_after_unit_read
  rw [h, map_zero] at hr
  norm_num at hr

private theorem B_before_unit_nonzero : B_before_unit ≠ 0 := by
  intro h
  have hr := B_before_unit_read
  rw [h, map_zero] at hr
  norm_num at hr

private theorem B_after_ne_before : B_after_unit ≠ B_before_unit := by
  intro h
  have hr := congrArg read2.hom h
  rw [B_after_unit_read, B_before_unit_read] at hr
  norm_num at hr

/-- Actual scalar coefficient maps on every term of the short coefficient sequence. -/
private def scaleDiagram (a : ℤ) : coefficientThree ⟶ coefficientThree where
  τ₁ := a • 𝟙 integers
  τ₂ := a • 𝟙 integers
  τ₃ := a • 𝟙 modThree
  comm₁₂ := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  comm₂₃ := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

private def mixedScaleDiagram (a : ℤ) : S ⟶ S :=
  coefficientFunctor.mapShortComplex.map (scaleDiagram a)

private theorem scale_connecting (a : ℤ) (n : ℕ) :
    δ n ≫ HomologicalComplex.homologyMap (mixedScaleDiagram a).τ₁.underlying n =
      HomologicalComplex.homologyMap (mixedScaleDiagram a).τ₃.underlying (n + 1) ≫ δ n :=
  connecting_naturality S hS hS (mixedScaleDiagram a) n

private def coefficientEndo (M : ModuleCat ℤ) (a : ℤ) : complex M ⟶ complex M :=
  (coefficientMap (a • 𝟙 M)).underlying

private theorem coefficientEndo_eq (M : ModuleCat ℤ) (a : ℤ) :
    coefficientEndo M a = a • 𝟙 (complex M) := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => apply ModuleCat.hom_ext; ext p i; rfl
  | succ n =>
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p <;> rfl
    | succ n => apply ModuleCat.hom_ext; ext p <;> rfl

private theorem coefficientEndo_homology (M : ModuleCat ℤ) (a : ℤ) (n : ℕ) :
    HomologicalComplex.homologyMap (coefficientEndo M a) n = a • 𝟙 ((complex M).homology n) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.down ℕ) n).map
    (coefficientEndo M a) = _
  rw [coefficientEndo_eq, Functor.map_zsmul, Functor.map_id]

private abbrev Poly := Polynomial ℤ
private abbrev f : ℤ →+* Poly := algebraMap ℤ Poly
private abbrev restrictedPoly :=
  (ModuleCat.restrictScalars f).obj (ModuleCat.of Poly Poly)

private def restrictedPolyEquiv : restrictedPoly ≃ₗ[ℤ] Poly where
  toFun x := x
  invFun x := x
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' r x := by
    change algebraMap ℤ Poly r * x = r • x
    simp [Algebra.smul_def]

private instance : Module.Flat ℤ restrictedPoly :=
  Module.Flat.of_linearEquiv restrictedPolyEquiv

/-- The right coefficient module is not flat: it destroys the actual injective map 3. -/
private theorem right_coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro hflat
  letI : Module.Flat ℤ (ZMod 3) := hflat
  have hinj : Function.Injective (multiplyThree.hom.lTensor (ZMod 3)) :=
    Module.Flat.lTensor_preserves_injective_linearMap multiplyThree.hom
      ((ModuleCat.mono_iff_injective multiplyThree).1 coefficientThree_shortExact.mono_f)
  let x := (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)
  have hz : multiplyThree.hom.lTensor (ZMod 3) x = 0 := by
    change (1 : ZMod 3) ⊗ₜ[ℤ] ((3 : ℤ) • (1 : ℤ)) = 0
    rw [← TensorProduct.smul_tmul]
    have h : (3 : ℤ) • (1 : ZMod 3) = 0 := by norm_num
    rw [h, TensorProduct.zero_tmul]
  have hx : x = 0 := hinj (hz.trans (map_zero _).symm)
  have hr := congrArg (TensorProduct.rid ℤ (ZMod 3)) hx
  norm_num [x] at hr

example : (S.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).ShortExact := hS
example : ¬ Nonempty coefficientThree.Splitting := coefficientThree_not_split
example : ¬ Nonempty ((S.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).map
    (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) 1)).Splitting :=
  bockstein_degree_one_not_split
example : ¬ Nonempty ((S.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).map
    (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) 2)).Splitting :=
  bockstein_degree_ge_two_not_split 0
example : ¬ Module.Flat ℤ (ZMod 3) := right_coefficient_not_flat

example : rightUnit ≠ 0 := rightUnit_nonzero
example : bocksteinUnit ≠ 0 := bocksteinUnit_nonzero
example : read1.hom bocksteinUnit = 1 := bockstein_unit_read
example : B_after_unit ≠ 0 := B_after_unit_nonzero
example : B_before_unit ≠ 0 := B_before_unit_nonzero
example : read2.hom B_after_unit = 2 := B_after_unit_read
example : read2.hom B_before_unit = 1 := B_before_unit_read
example : B_after_unit ≠ B_before_unit := B_after_ne_before

example : B_after_unit + B_before_unit = 0 := by
  have h := congrArg (fun g : R.homology 2 ⟶ L.homology 2 => g.hom rightUnit)
    (connecting_homologyB_add S hS 1)
  exact h

example : read1.hom (((connectingBComplexMap S hS).f 1).hom rightUnit) = 1 :=
  bockstein_unit_read

example : (connectingBComplexMap S hS).f 1 ≫ (negativeHomologyBComplex S.X₁).d 1 2 =
    (successorHomologyBComplex S.X₃).d 1 2 ≫ (connectingBComplexMap S hS).f 2 :=
  (connectingBComplexMap S hS).comm 1 2

example : δ 1 ≫ (mixed integers).homologyB 1 =
    -((mixed modThree).homologyB 2 ≫ δ 2) := connecting_homologyB_eq_neg S hS 1

example : (mixedScaleDiagram 2).τ₃.underlying.f 2 =
    coefficientComponent ((2 : ℤ) • 𝟙 modThree) 2 := rfl

example : δ 1 ≫ HomologicalComplex.homologyMap (mixedScaleDiagram 2).τ₁.underlying 1 =
    HomologicalComplex.homologyMap (mixedScaleDiagram 2).τ₃.underlying 2 ≫ δ 1 :=
  scale_connecting 2 1

example : read1.hom ((δ 1).hom
    ((HomologicalComplex.homologyMap (coefficientEndo modThree 2) 2).hom rightUnit)) = 2 := by
  rw [coefficientEndo_homology]
  change read1.hom ((δ 1).hom ((2 : ℤ) • rightUnit)) = 2
  rw [map_smul, map_smul, bockstein_unit_read]
  norm_num

example : read2.hom (((mixed integers).homologyB 1).hom
    ((δ 1).hom ((HomologicalComplex.homologyMap (coefficientEndo modThree 2) 2).hom rightUnit))) = 1 := by
  rw [coefficientEndo_homology]
  change read2.hom (((mixed integers).homologyB 1).hom ((δ 1).hom ((2 : ℤ) • rightUnit))) = 1
  rw [map_smul, map_smul, map_smul, B_after_unit_read]
  norm_num

example : ((scalarSequence f S).map (MixedComplex.underlyingFunctor _)).ShortExact :=
  scalarSequence_shortExact f S hS

example : (scalarHomologyComparison f S.X₃ 2).inv ≫
    connecting (scalarSequence f S) (scalarSequence_shortExact f S hS) 1 ≫
      (scalarHomologyComparison f S.X₁ 1).hom =
    (ModuleCat.extendScalars f).map (δ 1) := scalar_connecting f S hS 1

example : (scalarHomologyComparison f S.X₃ 2).inv ≫
    connecting (scalarSequence f S) (scalarSequence_shortExact f S hS) 1 ≫
      (imageObj (ModuleCat.extendScalars f) S.X₁).homologyB 1 ≫
      (scalarHomologyComparison f S.X₁ 2).hom =
    -((ModuleCat.extendScalars f).map ((mixed modThree).homologyB 2 ≫ δ 2)) :=
  scalar_connecting_B f S hS 1

end MathlibExtTest.NonsplitBockstein
