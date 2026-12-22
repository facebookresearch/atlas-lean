/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberIntegerHomologyNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero multiplication map on integer-chain cofiber homology

The arrow is multiplication by three on an integer complex concentrated in
chain degree zero. Multiplication by two on both sides forms a square. Its
cofiber map acts by two on homology. A preformed target cycle and a reader into
integers modulo three prove that the class and its image are nonzero. A second
class is formed directly in the integer-indexed cofiber before comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.IntegerCofiberMultiplication

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev T : C := ModuleCat.of ℤ (ZMod 3)
private def twice : Z ⟶ Z := (2 : ℤ) • 𝟙 Z
private def threeTimes : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
private def residue : Z ⟶ T :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 3)).toIntLinearMap)
private abbrev S : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private def f : S ⟶ S := (ChainComplex.single₀ C).map threeTimes
private def vertical : S ⟶ S := (ChainComplex.single₀ C).map twice
private abbrev φ := Arrow.mk f
private abbrev K : ChainComplex C ℕ := homotopyCofiber f

private theorem hNat : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
  fun j ↦ ⟨j + 1, by simp⟩

private theorem hInt : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
  fun j ↦ ⟨j + 1, by simp⟩

private abbrev e := ComplexShape.embeddingDownNatToInt

private lemma twice_value (n : ℤ) : twice.hom n = 2 * n := by
  simp [twice, zsmul_eq_mul]

private lemma threeTimes_value (n : ℤ) : threeTimes.hom n = 3 * n := by
  simp [threeTimes, zsmul_eq_mul]

private lemma residue_value (n : ℤ) : residue.hom n = (n : ZMod 3) := by
  simp [residue]

private lemma f_value (n : ℤ) : (f.f 0).hom n = 3 * n := by
  have h := congrArg (fun a : Z ⟶ Z => a.hom n)
    (ChainComplex.single₀_map_f_zero threeTimes)
  simpa only [f, threeTimes_value] using h

private lemma vertical_value (n : ℤ) : (vertical.f 0).hom n = 2 * n := by
  have h := congrArg (fun a : Z ⟶ Z => a.hom n)
    (ChainComplex.single₀_map_f_zero twice)
  simpa only [vertical, twice_value] using h

private def square : φ ⟶ φ :=
  Arrow.homMk' vertical vertical (by
    have h : threeTimes ≫ twice = twice ≫ threeTimes := by
      ext n
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, twice_value, threeTimes_value]
      ring
    simpa only [f, vertical, Functor.map_comp] using
      congrArg (fun t => (ChainComplex.single₀ C).map t) h)

private def M : K ⟶ K := (homotopyCofiberFunctor hNat).map square
private def rawTarget₀ : Z ⟶ K.X 0 := homotopyCofiber.inrX f 0
private def rawReader₀ : K.X 0 ⟶ T := homotopyCofiber.sndX f 0 ≫ residue
private abbrev sc₀ : ShortComplex C := K.sc 0

private lemma no_degree_below_zero :
    ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp

private lemma degree_zero_differential_zero : K.d 0 0 = 0 :=
  K.shape 0 0 (by simp)

private lemma residue_three_zero : threeTimes ≫ residue = 0 := by
  ext n
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, residue_value, threeTimes_value, Int.cast_mul]
  norm_num

private lemma endpoint_differential_zero : S.d 1 0 = 0 := by
  have h : IsZero (S.X 1) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by omega)
  exact h.eq_of_src _ _

private lemma differential_reader_zero : K.d 1 0 ≫ rawReader₀ = 0 := by
  have h := congrArg (fun a => a ≫ residue)
    (homotopyCofiber.d_sndX f 1 0 (by simp))
  simpa only [rawReader₀, homotopyCofiber_d, Category.assoc,
    Preadditive.add_comp, f, ChainComplex.single₀_map_f_zero,
    residue_three_zero, endpoint_differential_zero,
    comp_zero, zero_comp, add_zero] using h

private def rawCycles : Z ⟶ K.cycles 0 :=
  K.liftCycles rawTarget₀ 0 (by simp) (by
    rw [degree_zero_differential_zero, comp_zero])

private def rawClass : Z ⟶ K.homology 0 := rawCycles ≫ K.homologyπ 0

private def homologyReader : K.homology 0 ⟶ T :=
  (K.homologyIsCokernel (i := 1) (j := 0) (by simp)).desc
    (CokernelCofork.ofπ (K.iCycles 0 ≫ rawReader₀) (by
      rw [← Category.assoc, HomologicalComplex.toCycles_i]
      exact differential_reader_zero))

private lemma homologyReader_π :
    K.homologyπ 0 ≫ homologyReader = K.iCycles 0 ≫ rawReader₀ := by
  dsimp only [homologyReader]
  exact Cofork.IsColimit.π_desc _

private lemma rawClass_reader : rawClass ≫ homologyReader = residue := by
  rw [rawClass, Category.assoc, homologyReader_π, ← Category.assoc]
  simp only [rawCycles, HomologicalComplex.liftCycles_i, rawReader₀,
    rawTarget₀, Category.assoc, homotopyCofiber.inrX_sndX_assoc]

private lemma rawTarget_map : rawTarget₀ ≫ M.f 0 = twice ≫ rawTarget₀ := by
  have h := homotopyCofiber.inrX_mapArrowHom hNat square 0
  change rawTarget₀ ≫ M.f 0 = twice ≫ rawTarget₀ at h
  exact h

private lemma rawCycles_map : rawCycles ≫ cyclesMap M 0 = twice ≫ rawCycles := by
  apply (cancel_mono (K.iCycles 0)).1
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
    rawCycles, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.liftCycles_i] using rawTarget_map

private lemma rawClass_map : rawClass ≫ homologyMap M 0 = twice ≫ rawClass := by
  calc
    rawClass ≫ homologyMap M 0 =
        (rawCycles ≫ cyclesMap M 0) ≫ K.homologyπ 0 := by
      simp only [rawClass, Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = twice ≫ rawClass := by
      rw [rawCycles_map]
      simp only [rawClass, Category.assoc]

private lemma rawClass_epi : Epi rawClass := by
  letI : IsIso rawTarget₀ :=
    ⟨⟨homotopyCofiber.sndX f 0, homotopyCofiber.inrX_sndX f 0,
      homotopyCofiber.sndX_inrX f 0 no_degree_below_zero⟩⟩
  letI : IsIso (K.iCycles 0) := by
    dsimp only [HomologicalComplex.iCycles]
    apply (K.sc 0).isIso_iCycles
    dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
      HomologicalComplex.shortComplexFunctor']
    exact K.shape 0 _ no_degree_below_zero
  have heq : rawCycles = rawTarget₀ ≫ inv (K.iCycles 0) := by
    apply (cancel_mono (K.iCycles 0)).1
    simp only [rawCycles, HomologicalComplex.liftCycles_i,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  letI : IsIso rawCycles := by rw [heq]; infer_instance
  dsimp only [rawClass]
  infer_instance

private lemma homologyMap_twice : homologyMap M 0 = (2 : ℤ) • 𝟙 (K.homology 0) := by
  letI := rawClass_epi
  apply (cancel_epi rawClass).1
  rw [rawClass_map]
  simp only [twice, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

private abbrev SI : ChainComplex C ℤ := S.extend e
private abbrev fI : SI ⟶ SI := extendMap f e
private abbrev KI : ChainComplex C ℤ := homotopyCofiber fI
private def squareI : Arrow.mk fI ⟶ Arrow.mk fI := ((e).extendFunctor C).mapArrow.map square
private def MI : KI ⟶ KI := (homotopyCofiberFunctor hInt).map squareI
private def sourceInteger₀ : Z ⟶ SI.X 0 := (S.extendXIso e (i := 0) rfl).inv

private lemma source_integer_differential_zero : SI.d 0 (-1) = 0 := by
  have h : IsZero (SI.X (-1)) := S.isZero_extend_X e (-1) (by
    intro n
    change (n : ℤ) ≠ -1
    omega)
  exact h.eq_of_tgt _ _

private def sourceIntegerCycles : Z ⟶ SI.cycles 0 :=
  SI.liftCycles sourceInteger₀ (-1) (by simp) (by
    rw [source_integer_differential_zero, comp_zero])

private def rawIntegerCycles : Z ⟶ KI.cycles 0 :=
  sourceIntegerCycles ≫ cyclesMap (homotopyCofiber.inr fI) 0

private def rawIntegerClass : Z ⟶ KI.homology 0 :=
  rawIntegerCycles ≫ KI.homologyπ 0

private lemma rawIntegerCycles_i :
    rawIntegerCycles ≫ KI.iCycles 0 = sourceInteger₀ ≫ homotopyCofiber.inrX fI 0 := by
  simp only [rawIntegerCycles, Category.assoc, HomologicalComplex.cyclesMap_i,
    sourceIntegerCycles, HomologicalComplex.liftCycles_i_assoc,
    homotopyCofiber.inr_f]

private abbrev θ := homotopyCofiber.extendIso f e
private abbrev χ := (homotopyCofiber.integerHomologyComparison C 0).app φ

private lemma rawIntegerTarget_compare :
    sourceInteger₀ ≫ homotopyCofiber.inrX fI 0 ≫ θ.hom.f 0 ≫
        (K.extendXIso e (i := 0) rfl).hom = rawTarget₀ := by
  have h := congrArg (fun a => sourceInteger₀ ≫ a.f (0 : ℤ) ≫
    (K.extendXIso e (i := 0) rfl).hom)
    (homotopyCofiber.inr_extendIso_hom (φ := f) (e := e))
  simpa only [HomologicalComplex.comp_f, homotopyCofiber.inr_f,
    HomologicalComplex.extendMap_f (homotopyCofiber.inr f) e (i := 0) rfl,
    sourceInteger₀, θ, rawTarget₀, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

private lemma rawIntegerCycles_compare :
    rawIntegerCycles ≫ cyclesMap θ.hom 0 ≫ (K.extendCyclesIso e rfl).hom = rawCycles := by
  apply (cancel_mono (K.iCycles 0)).1
  calc
    (rawIntegerCycles ≫ cyclesMap θ.hom 0 ≫ (K.extendCyclesIso e rfl).hom) ≫
        K.iCycles 0 =
      (rawIntegerCycles ≫ KI.iCycles 0) ≫ θ.hom.f 0 ≫
        (K.extendXIso e (i := 0) rfl).hom := by
      simp only [Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles,
        HomologicalComplex.cyclesMap_i]
    _ = rawTarget₀ := by
      rw [rawIntegerCycles_i]
      exact rawIntegerTarget_compare
    _ = rawCycles ≫ K.iCycles 0 := by
      simp only [rawCycles, HomologicalComplex.liftCycles_i]

private lemma rawIntegerClass_compare : rawIntegerClass ≫ χ.hom = rawClass := by
  rw [show χ.hom = homologyMap θ.hom 0 ≫ (K.extendHomologyIso e rfl).hom from
    homotopyCofiber.integerHomologyComparison_hom_app C 0 φ]
  calc
    rawIntegerClass ≫ homologyMap θ.hom 0 ≫ (K.extendHomologyIso e rfl).hom =
        (rawIntegerCycles ≫ cyclesMap θ.hom 0 ≫
          (K.extendCyclesIso e rfl).hom) ≫ K.homologyπ 0 := by
      simp only [rawIntegerClass, Category.assoc,
        HomologicalComplex.homologyπ_naturality,
        HomologicalComplex.homologyπ_extendHomologyIso_hom]
    _ = rawClass := by rw [rawIntegerCycles_compare]; rfl

private lemma integer_map_naturality : homologyMap MI 0 ≫ χ.hom = χ.hom ≫ homologyMap M 0 := by
  simpa only [MI, M, squareI, homotopyCofiberFunctor_map, χ] using
    homotopyCofiber.integerHomologyComparison_naturality C 0 square

private lemma integer_homologyMap_twice :
    homologyMap MI 0 = (2 : ℤ) • 𝟙 (KI.homology 0) := by
  apply (cancel_mono χ.hom).1
  rw [integer_map_naturality, homologyMap_twice]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

private lemma rawClass_map_reader : rawClass ≫ homologyMap M 0 ≫ homologyReader = twice ≫ residue := by
  rw [← Category.assoc, rawClass_map, Category.assoc, rawClass_reader]

private lemma rawIntegerClass_map_reader :
    rawIntegerClass ≫ homologyMap MI 0 ≫ χ.hom ≫ homologyReader = twice ≫ residue := by
  calc
    rawIntegerClass ≫ homologyMap MI 0 ≫ χ.hom ≫ homologyReader =
        rawIntegerClass ≫ χ.hom ≫ homologyMap M 0 ≫ homologyReader := by
      simpa only [Category.assoc] using
        congrArg (fun a => rawIntegerClass ≫ a ≫ homologyReader) integer_map_naturality
    _ = twice ≫ residue := by
      rw [← Category.assoc, rawIntegerClass_compare]
      exact rawClass_map_reader

private lemma rawClass_reader_one :
    homologyReader.hom (rawClass.hom 1) = (1 : ZMod 3) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, residue_value, Int.cast_one] using
    congrArg (fun a => a.hom 1) rawClass_reader

private lemma rawClass_map_reader_one :
    homologyReader.hom ((rawClass ≫ homologyMap M 0).hom 1) = (2 : ZMod 3) := by
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply, twice_value, residue_value] using
    congrArg (fun a => a.hom 1) rawClass_map_reader

private lemma rawIntegerClass_map_reader_one :
    (χ.hom ≫ homologyReader).hom ((rawIntegerClass ≫ homologyMap MI 0).hom 1) =
      (2 : ZMod 3) := by
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply, twice_value, residue_value] using
    congrArg (fun a => a.hom 1) rawIntegerClass_map_reader

example : (f.f 0).hom 1 = (3 : ℤ) := by simpa only [mul_one] using f_value 1

example : (square.right.f 0).hom 1 = (2 : ℤ) := by
  simpa only [square, mul_one] using vertical_value 1

example : (homotopyCofiber.inlX f 0 1 (by simp) ≫ K.d 1 0 ≫
    homotopyCofiber.sndX f 0).hom 1 = (3 : ℤ) := by
  have h := homotopyCofiber.inlX_d' f 1 0 (by simp) no_degree_below_zero
  simpa only [Category.assoc, homotopyCofiber_d,
    homotopyCofiber.inrX_sndX_assoc, f_value, mul_one] using
      congrArg (fun a => (a ≫ homotopyCofiber.sndX f 0).hom 1) h

example : homologyReader.hom (rawClass.hom 1) = (1 : ZMod 3) := rawClass_reader_one

example : rawClass.hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => homologyReader.hom x) h
  rw [rawClass_reader_one, map_zero] at hv
  norm_num at hv

example : homologyMap M 0 = (2 : ℤ) • 𝟙 (K.homology 0) := homologyMap_twice

example : (rawClass ≫ homologyMap M 0 ≫ homologyReader).hom 1 = (2 : ZMod 3) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using rawClass_map_reader_one

example : (rawClass ≫ homologyMap M 0).hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => homologyReader.hom x) h
  rw [rawClass_map_reader_one, map_zero] at hv
  norm_num at hv

example : rawIntegerClass ≫ χ.hom = rawClass := rawIntegerClass_compare

example : homologyMap MI 0 = (2 : ℤ) • 𝟙 (KI.homology 0) := integer_homologyMap_twice

example : (rawIntegerClass ≫ homologyMap MI 0 ≫ χ.hom ≫ homologyReader).hom 1 =
    (2 : ZMod 3) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    rawIntegerClass_map_reader_one

example : (rawIntegerClass ≫ homologyMap MI 0).hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (χ.hom ≫ homologyReader).hom x) h
  rw [rawIntegerClass_map_reader_one, map_zero] at hv
  norm_num at hv

example :
    homologyMap ((homotopyCofiberFunctor hNat).map (square ≫ square)) 0 =
      (4 : ℤ) • 𝟙 (K.homology 0) := by
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
  change homologyMap M 0 ≫ homologyMap M 0 = _
  rw [homologyMap_twice, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  simp only [Category.id_comp, smul_smul]
  norm_num

end MathlibExtTest.IntegerCofiberMultiplication
