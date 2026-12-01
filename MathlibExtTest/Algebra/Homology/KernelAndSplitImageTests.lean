/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.HomologicalComplexKernelHomology
import MathlibExt.Algebra.Homology.HomotopyEquivOnSplitImages
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Integer kernel comparisons and compatible direct summands

A zero-differential cochain complex has an integer copy in every degree, in particular
degrees zero, one and two. A map supported in degree two is multiplication by two there.
Its kernel has zero degree-two term, while the local degree-one comparison preserves
an independently formed class with coordinate one. Degree zero is also tested for a map
nonzero in degree one. A negative coordinate swap on `ℤ²` exchanges two actual direct
summands and induces negative, nonzero forward and inverse maps on their integer copies.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.KernelComparison

private abbrev MC := ModuleCat.{0} ℤ
private abbrev Z : MC := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.up ℕ

private def K : CochainComplex MC ℕ :=
  CochainComplex.of (fun _ => Z) (fun _ => 0) (fun _ => by simp)

private lemma K_d (i j : ℕ) : K.d i j = 0 := by
  simp [K, CochainComplex.of.d]

private def twice : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private lemma twice_apply (r : ℤ) : twice.hom r = 2 * r := by
  simp [twice, smul_eq_mul]

private lemma twice_injective : Function.Injective twice.hom := by
  intro a b h
  have h2 : (2 : ℤ) * a = 2 * b := by simpa only [twice_apply] using h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2

private def degreeTwo : K ⟶ K where
  f i := if i = 2 then twice else 0
  comm' _ _ _ := by simp [K_d]

private def positiveDegrees : K ⟶ K where
  f i := if i = 0 then 0 else twice
  comm' _ _ _ := by simp [K_d]

private def S (n : ℕ) : CochainComplex MC ℕ := (HomologicalComplex.single MC c n).obj Z
private def singleIso (n : ℕ) : (S n).X n ≅ Z := HomologicalComplex.singleObjXSelf c n Z

private lemma S_d (n i j : ℕ) : (S n).d i j = 0 := by simp [S]

private def generatorMap (n : ℕ) : S n ⟶ K where
  f i := if h : i = n then eqToHom (congrArg (S n).X h) ≫ (singleIso n).hom else 0
  comm' i j _ := by simp [S_d, K_d]

private lemma generatorMap_self (n : ℕ) : (generatorMap n).f n = (singleIso n).hom := by
  simp [generatorMap]

private def singleCycleLift (n : ℕ) : Z ⟶ (S n).cycles n :=
  (S n).liftCycles (singleIso n).inv (c.next n) rfl (by simp [S_d])

private def cycleLift (n : ℕ) : Z ⟶ K.cycles n :=
  K.liftCycles (𝟙 Z) (c.next n) rfl (by simp [K_d])

private def singleClass (n : ℕ) (r : ℤ) : (S n).homology n :=
  ((singleCycleLift n) ≫ (S n).homologyπ n).hom r

private def rawClass (n : ℕ) (r : ℤ) : K.homology n :=
  ((cycleLift n) ≫ K.homologyπ n).hom r

private def decoder (n : ℕ) : K.homology n ⟶ Z :=
  (K.isoHomologyπ (c.prev n) n rfl (K_d _ _)).inv ≫ K.iCycles n

private lemma singleCycleLift_i (n : ℕ) :
    singleCycleLift n ≫ (S n).iCycles n = (singleIso n).inv := by
  simp only [singleCycleLift, HomologicalComplex.liftCycles_i]

private lemma cycleLift_i (n : ℕ) : cycleLift n ≫ K.iCycles n = 𝟙 Z := by
  simp only [cycleLift, HomologicalComplex.liftCycles_i]

private lemma homologyπ_decoder (n : ℕ) : K.homologyπ n ≫ decoder n = K.iCycles n := by
  simp only [decoder, ← Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id,
    Category.id_comp]

private lemma decoder_value (n : ℕ) (r : ℤ) : (decoder n).hom (rawClass n r) = r := by
  change (cycleLift n ≫ K.homologyπ n ≫ decoder n).hom r = r
  simp only [homologyπ_decoder, cycleLift_i, ModuleCat.hom_id, LinearMap.id_apply]

private lemma generatorMap_class (n : ℕ) (r : ℤ) :
    (HomologicalComplex.homologyMap (generatorMap n) n).hom (singleClass n r) =
      rawClass n r := by
  have hc : singleCycleLift n ≫ HomologicalComplex.cyclesMap (generatorMap n) n =
      cycleLift n := by
    apply (cancel_mono (K.iCycles n)).1
    calc
      (singleCycleLift n ≫ HomologicalComplex.cyclesMap (generatorMap n) n) ≫ K.iCycles n =
          singleCycleLift n ≫ (S n).iCycles n ≫ (generatorMap n).f n := by
        rw [Category.assoc, HomologicalComplex.cyclesMap_i]
      _ = (singleIso n).inv ≫ (singleIso n).hom := by
        rw [← Category.assoc, singleCycleLift_i, generatorMap_self]
      _ = 𝟙 Z := (singleIso n).inv_hom_id
      _ = cycleLift n ≫ K.iCycles n := (cycleLift_i n).symm
  have hv := ConcreteCategory.congr_hom hc r
  have hp := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (generatorMap n) n)
    ((singleCycleLift n).hom r)
  change (HomologicalComplex.homologyMap (generatorMap n) n).hom (singleClass n r) =
    (K.homologyπ n).hom
      ((HomologicalComplex.cyclesMap (generatorMap n) n).hom ((singleCycleLift n).hom r)) at hp
  change (HomologicalComplex.cyclesMap (generatorMap n) n).hom ((singleCycleLift n).hom r) =
    (cycleLift n).hom r at hv
  exact hp.trans (congrArg (K.homologyπ n).hom hv)

private lemma generatorOne_killed : generatorMap 1 ≫ degreeTwo = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 1 <;> simp [HomologicalComplex.comp_f, generatorMap, degreeTwo, hi]

private lemma generatorZero_killed : generatorMap 0 ≫ positiveDegrees = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0 <;> simp [HomologicalComplex.comp_f, generatorMap, positiveDegrees, hi]

private def kernelClassOne : (kernel degreeTwo).homology 1 :=
  (HomologicalComplex.homologyMap
    (kernel.lift degreeTwo (generatorMap 1) generatorOne_killed) 1).hom (singleClass 1 1)

private def kernelClassZero : (kernel positiveDegrees).homology 0 :=
  (HomologicalComplex.homologyMap
    (kernel.lift positiveDegrees (generatorMap 0) generatorZero_killed) 0).hom (singleClass 0 1)

private def oneComparison := HomologicalComplex.kernelHomologyOneIso degreeTwo
  (by simp [degreeTwo]) (by simp [degreeTwo])
private def zeroComparison := HomologicalComplex.kernelHomologyZeroIso positiveDegrees
  (by simp [positiveDegrees])

private lemma kernel_one_value : oneComparison.hom.hom kernelClassOne = rawClass 1 1 := by
  change (HomologicalComplex.homologyMap
    (kernel.lift degreeTwo (generatorMap 1) generatorOne_killed) 1 ≫
      HomologicalComplex.homologyMap (kernel.ι degreeTwo) 1).hom (singleClass 1 1) = _
  rw [← HomologicalComplex.homologyMap_comp, kernel.lift_ι]
  exact generatorMap_class 1 1

private lemma kernel_zero_value : zeroComparison.hom.hom kernelClassZero = rawClass 0 1 := by
  change (HomologicalComplex.homologyMap
    (kernel.lift positiveDegrees (generatorMap 0) generatorZero_killed) 0 ≫
      HomologicalComplex.homologyMap (kernel.ι positiveDegrees) 0).hom (singleClass 0 1) = _
  rw [← HomologicalComplex.homologyMap_comp, kernel.lift_ι]
  exact generatorMap_class 0 1

private lemma degreeTwo_kernel_component_zero : (kernel.ι degreeTwo).f 2 = 0 := by
  letI : Mono (degreeTwo.f 2) := (ModuleCat.mono_iff_injective _).2 (by
    simpa only [degreeTwo, if_pos rfl] using twice_injective)
  apply (cancel_mono (degreeTwo.f 2)).1
  have h := HomologicalComplex.congr_hom (kernel.condition degreeTwo) 2
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, Category.zero_comp] using h

private lemma degreeTwo_kernel_subsingleton : Subsingleton ((kernel degreeTwo).X 2) := by
  refine ⟨fun x y => (ModuleCat.mono_iff_injective ((kernel.ι degreeTwo).f 2)).1
    inferInstance ?_⟩
  change ((kernel.ι degreeTwo).f 2).hom x = ((kernel.ι degreeTwo).f 2).hom y
  simp only [degreeTwo_kernel_component_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The map really is multiplication by two in degree two, whose kernel term is zero. -/
example : (degreeTwo.f 2).hom (1 : ℤ) = 2 ∧ Subsingleton ((kernel degreeTwo).X 2) := by
  exact ⟨by simpa only [degreeTwo, if_pos rfl, mul_one] using twice_apply 1,
    degreeTwo_kernel_subsingleton⟩

/-- A raw nonzero kernel class maps to the original class of one despite that zero next term. -/
example : oneComparison.hom.hom kernelClassOne = rawClass 1 1 ∧
    (decoder 1).hom (oneComparison.hom.hom kernelClassOne) = 1 ∧ kernelClassOne ≠ 0 := by
  refine ⟨kernel_one_value, ?_, ?_⟩
  · rw [kernel_one_value]
    exact decoder_value 1 1
  · intro h
    have hv := congrArg (decoder 1).hom kernel_one_value
    rw [h, map_zero, map_zero, decoder_value] at hv
    exact zero_ne_one hv

/-- Degree zero needs no vanishing in degree one: that component is still multiplication by two. -/
example : (positiveDegrees.f 1).hom (1 : ℤ) = 2 ∧
    zeroComparison.hom.hom kernelClassZero = rawClass 0 1 ∧
    (decoder 0).hom (zeroComparison.hom.hom kernelClassZero) = 1 := by
  refine ⟨by simpa only [positiveDegrees, if_neg (by decide : (1 : ℕ) ≠ 0), mul_one]
    using twice_apply 1,
    kernel_zero_value, ?_⟩
  rw [kernel_zero_value]
  exact decoder_value 0 1

/-- The arbitrary-shape API specializes to the same earned local comparison. -/
example : (HomologicalComplex.kernelHomologyIsoOfZeroComponents degreeTwo 1
      (by simp [degreeTwo]) (by simp [degreeTwo, CochainComplex.prev_nat_succ])).hom.hom
      kernelClassOne = rawClass 1 1 := kernel_one_value

end MathlibExtTest.KernelComparison

namespace MathlibExtTest.SplitImageComparison

private abbrev MC := ModuleCat.{0} ℤ
private abbrev Z : MC := ModuleCat.of ℤ ℤ
private abbrev U : MC := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev single := ChainComplex.single₀ MC
private abbrev ambient := single.obj U
private abbrev summand := single.obj Z

private def minusSwap : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (-x.2, -x.1)
  invFun x := (-x.2, -x.1)
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

private def ambientBaseIso : U ≅ U where
  hom := ModuleCat.ofHom minusSwap.toLinearMap
  inv := ModuleCat.ofHom minusSwap.symm.toLinearMap
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact minusSwap.symm_apply_apply x
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact minusSwap.apply_symm_apply x

private def ambientIso : ambient ≅ ambient := single.mapIso ambientBaseIso
private def f : ambient ⟶ ambient := ambientIso.hom
private def g : ambient ⟶ ambient := ambientIso.inv
private def inFirst : Z ⟶ U := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def first : U ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def inSecond : Z ⟶ U := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
private def second : U ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private def iK : summand ⟶ ambient := single.map inFirst
private def pK : ambient ⟶ summand := single.map first
private def iL : summand ⟶ ambient := single.map inSecond
private def pL : ambient ⟶ summand := single.map second

private lemma first_retract : inFirst ≫ first = 𝟙 Z := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
private lemma second_retract : inSecond ≫ second = 𝟙 Z := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
private lemma hK : iK ≫ pK = 𝟙 summand := by
  simp only [iK, pK, ← Functor.map_comp, first_retract, Functor.map_id]
private lemma hL : iL ≫ pL = 𝟙 summand := by
  simp only [iL, pL, ← Functor.map_comp, second_retract, Functor.map_id]

private lemma baseProjector :
    (first ≫ inFirst) ≫ ambientBaseIso.hom = ambientBaseIso.hom ≫ (second ≫ inSecond) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rfl

private lemma hProjector : (pK ≫ iK) ≫ f = f ≫ (pL ≫ iL) := by
  change (single.map first ≫ single.map inFirst) ≫ single.map ambientBaseIso.hom =
    single.map ambientBaseIso.hom ≫ (single.map second ≫ single.map inSecond)
  simpa only [Functor.map_comp] using congrArg single.map baseProjector

private def comparison : HomotopyEquiv summand summand :=
  HomologicalComplex.homotopyEquivOnSplitImages f g ambientIso.inv_hom_id
    (Homotopy.ofEq ambientIso.hom_inv_id) iK pK hK iL pL hL hProjector

/-- The ambient comparison exchanges the axes and changes the sign of a nonzero integer. -/
example : (f.f 0).hom (3, 0) = (0, -3) ∧ (g.f 0).hom (0, 3) = (-3, 0) := by
  constructor <;>
    simp [f, g, ambientIso, ambientBaseIso, minusSwap, ChainComplex.single₀_map_f_zero]

/-- The forward direct-summand map has the independently expected negative value. -/
example : (comparison.hom.f 0).hom (3 : ℤ) = -3 := by
  simp [comparison, HomologicalComplex.homotopyEquivOnSplitImages,
    HomologicalComplex.splitImageForward, HomologicalComplex.comp_f,
    f, ambientIso, ambientBaseIso, iK, pL, inFirst, second, minusSwap,
    ChainComplex.single₀_map_f_zero]

/-- The inverse also has negative value, and their actual composite recovers the input. -/
example : (comparison.inv.f 0).hom (3 : ℤ) = -3 ∧
    ((comparison.hom ≫ comparison.inv).f 0).hom (3 : ℤ) = 3 := by
  constructor <;>
    simp [comparison, HomologicalComplex.homotopyEquivOnSplitImages,
      HomologicalComplex.splitImageForward, HomologicalComplex.splitImageInverse,
      HomologicalComplex.comp_f, f, g, ambientIso, ambientBaseIso,
      iK, pK, iL, pL, inFirst, first, inSecond, second, minusSwap,
      ChainComplex.single₀_map_f_zero]

end MathlibExtTest.SplitImageComparison
