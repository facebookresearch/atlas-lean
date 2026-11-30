/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.LinearAlgebra.Prod
import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingShiftProjection
meta import Mathlib.Tactic.NormNum

/-!
# A split three-term complex with surviving middle homology

The integer complex ℤ -> ℤ³ -> ℤ has first-coordinate inclusion and third-coordinate
projection. Both differentials are nonzero. Their generalized inverses project the first
coordinate and include the third. The normalized middle projector retains coordinate two.

The actual middle class of (0,7,0) is detected as 7 by a map from native homology.
Doubling induces value 14 on this class. Odd shifting negates a nonzero inverse, while
opposite transport and a genuinely higher universe lift retain the middle projection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace SplittingThreeTermHomologyTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev V := ModuleCat.of ℤ (ℤ × (ℤ × ℤ))
private def incoming : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℤ ℤ (ℤ × ℤ))
private def outgoing : V ⟶ Z := ModuleCat.ofHom
  ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ)))
private def incomingInverse : V ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ (ℤ × ℤ))
private def outgoingInverse : Z ⟶ V := ModuleCat.ofHom
  ((LinearMap.inr ℤ ℤ (ℤ × ℤ)).comp (LinearMap.inr ℤ ℤ ℤ))

private abbrev X : ℤ → C
  | 0 => Z
  | 1 => V
  | 2 => Z
  | _ => 0

private def differential : ∀ n : ℤ, X (n + 1) ⟶ X n
  | 0 => outgoing
  | 1 => incoming
  | _ => 0

private lemma differential_sq (n : ℤ) : differential (n + 1) ≫ differential n = 0 := by
  cases n with
  | ofNat n =>
      cases n with
      | zero =>
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          rfl
      | succ n =>
          cases n with
          | zero => exact zero_comp
          | succ n =>
              change _ ≫ (0 : X (Int.ofNat (n + 2) + 1) ⟶ X (Int.ofNat (n + 2))) = 0
              exact comp_zero
  | negSucc n =>
      change _ ≫ (0 : X (Int.negSucc n + 1) ⟶ X (Int.negSucc n)) = 0
      exact comp_zero

private abbrev K : ChainComplex C ℤ := ChainComplex.of X differential differential_sq

local instance instThreeTermDegreeZeroOfNat (n : ℕ) : OfNat (K.X 0) n :=
  inferInstanceAs (OfNat ℤ n)

private def inverseFamily : ∀ n : ℤ, K.X n ⟶ K.X (n + 1)
  | 0 => outgoingInverse
  | 1 => incomingInverse
  | _ => 0

private lemma inverse_law (n : ℤ) :
    K.d (n + 1) n = K.d (n + 1) n ≫ inverseFamily n ≫ K.d (n + 1) n := by
  change ChainComplex.of.d X differential (n + 1) n =
    ChainComplex.of.d X differential (n + 1) n ≫ inverseFamily n ≫
      ChainComplex.of.d X differential (n + 1) n
  simp only [ChainComplex.of_d]
  cases n with
  | ofNat n =>
      cases n with
      | zero =>
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨a, b, c⟩
          rfl
      | succ n =>
          cases n with
          | zero =>
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro z
              rfl
          | succ n =>
              change 0 = (0 : _) ≫ _ ≫ _
              simp only [zero_comp]
  | negSucc n =>
      change 0 = (0 : _) ≫ _ ≫ _
      simp only [zero_comp]

private abbrev s := ChainComplex.splittingOfDegreeOneHom K inverseFamily inverse_law
private lemma d10 : K.d 1 0 = outgoing := ChainComplex.of_d X differential 0
private lemma d21 : K.d 2 1 = incoming := ChainComplex.of_d X differential 1
private lemma d0neg : K.d 0 (-1) = 0 := by
  simpa [differential] using (ChainComplex.of_d X differential (-1))
private lemma s01 : s.hom 0 1 = outgoingInverse :=
  ChainComplex.splittingOfDegreeOneHom_hom_succ K inverseFamily inverse_law 0
private lemma s12 : s.hom 1 2 = incomingInverse :=
  ChainComplex.splittingOfDegreeOneHom_hom_succ K inverseFamily inverse_law 1
private lemma next_int (n : ℤ) : (ComplexShape.down ℤ).next n = n - 1 :=
  ChainComplex.next ℤ n
private lemma prev_int (n : ℤ) : (ComplexShape.down ℤ).prev n = n + 1 :=
  ChainComplex.prev ℤ n

private lemma normalize01 : s.normalize.hom 0 1 = outgoingInverse := by
  have hn : (ComplexShape.down ℤ).next (0 : ℤ) = -1 :=
    (next_int 0).trans (by decide)
  rw [Splitting.normalize_hom, hn]
  rw [d0neg, zero_comp, sub_zero, Category.id_comp, Splitting.reflexive_hom, s01, d10]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

private lemma normalize12 : s.normalize.hom 1 2 = incomingInverse := by
  have hn : (ComplexShape.down ℤ).next (1 : ℤ) = 0 :=
    (next_int 1).trans (by decide)
  rw [Splitting.normalize_hom, hn]
  rw [Splitting.reflexive_hom, Splitting.reflexive_hom, s01, s12, d10, d21]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b, c⟩
  change a - 0 = a
  exact sub_zero a

private def middle : K.X 1 ⟶ Z := ModuleCat.ofHom
  ((LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ)))
private def middleInclusion : Z ⟶ K.X 1 := ModuleCat.ofHom
  ((LinearMap.inr ℤ ℤ (ℤ × ℤ)).comp (LinearMap.inl ℤ ℤ ℤ))
private def middleProjector : K.X 1 ⟶ K.X 1 := middle ≫ middleInclusion

private lemma projector1 : s.normalizedHomologyProjector.f 1 = middleProjector := by
  rw [Splitting.normalizedHomologyProjector_f]
  change 𝟙 (K.X 1) - (K.d 1 ((ComplexShape.down ℤ).next 1) ≫
    s.normalize.hom ((ComplexShape.down ℤ).next 1) 1 +
      s.normalize.hom 1 ((ComplexShape.down ℤ).prev 1) ≫
        K.d ((ComplexShape.down ℤ).prev 1) 1) = middleProjector
  have hn : (ComplexShape.down ℤ).next (1 : ℤ) = 0 :=
    (next_int 1).trans (by decide)
  have hp : (ComplexShape.down ℤ).prev (1 : ℤ) = 2 :=
    (prev_int 1).trans (by decide)
  rw [hn, hp]
  rw [normalize01, normalize12, d10, d21]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b, c⟩
  change (a - (0 + a), (b - (0 + 0), c - (c + 0))) = (0, (b, 0))
  simp only [zero_add, add_zero, sub_zero, sub_self]

private def middlePoint : K.X 1 := (0, (7, 0))
private lemma middle_cycle : (K.sc 1).g middlePoint = 0 := by
  change (K.d 1 ((ComplexShape.down ℤ).next 1)).hom middlePoint = 0
  rw [next_int, sub_self, d10]
  rfl
private def middleClass := moduleCatCycleClass K 1 middlePoint middle_cycle

private lemma detector_boundary : K.toCycles 2 1 ≫ (K.iCycles 1 ≫ middle) = 0 := by
  rw [← Category.assoc, K.toCycles_i, d21]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

private def detector : K.homology 1 ⟶ Z :=
  (K.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℤ 1)).desc
    (CokernelCofork.ofπ (K.iCycles 1 ≫ middle) detector_boundary)

private lemma detector_projection : K.homologyπ 1 ≫ detector = K.iCycles 1 ≫ middle :=
  (K.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℤ 1)).fac
    (CokernelCofork.ofπ (K.iCycles 1 ≫ middle) detector_boundary) WalkingParallelPair.one

private lemma middle_value : detector.hom middleClass = (7 : ℤ) := by
  let z : K.cycles 1 := (K.sc 1).cyclesMk middlePoint middle_cycle
  have hz : (K.iCycles 1).hom z = middlePoint :=
    moduleCat_iCycles_cyclesMk K 1 middlePoint middle_cycle
  have h := ConcreteCategory.congr_hom detector_projection z
  change detector.hom middleClass = middle.hom ((K.iCycles 1).hom z) at h
  exact h.trans (congrArg middle.hom hz)

private def double : K ⟶ K := (2 : ℕ) • 𝟙 K
private lemma double_middle : (double.f 1).hom middlePoint = (2 : ℤ) • middlePoint := by
  rfl

example : (K.d 2 1).hom (1 : ℤ) = (1, (0, 0)) := by rw [d21]; rfl
example : (K.d 1 0).hom (0, (0, (1 : ℤ))) = 1 := by rw [d10]; rfl
example : (s.hom 1 2).hom (3, (7, 11)) = (3 : ℤ) := by rw [s12]; rfl

example : ((s.chainShift 1).hom 2 3).hom (3, (7, 11)) = (-3 : ℤ) := by
  change (((1 : ℤ).negOnePow • s.hom 1 2).hom (3, (7, 11))) = (-3 : ℤ)
  rw [s12]
  simp only [Int.negOnePow_one, Units.smul_def]
  change -(incomingInverse.hom (3, (7, 11))) = (-3 : ℤ)
  rfl

example : (s.normalizedHomologyProjector.f 1).hom (3, (7, 11)) = (0, (7, 0)) := by
  rw [projector1]
  rfl

example : detector.hom middleClass = (7 : ℤ) := middle_value

example : middleClass ≠ 0 := by
  intro h
  have hv := middle_value
  rw [h, map_zero] at hv
  norm_num at hv

example : detector.hom ((homologyMap double 1).hom middleClass) = (14 : ℤ) := by
  have hn := moduleCatCycleClass_naturality double 1 middlePoint middle_cycle
  simp only [double_middle] at hn
  have hs := moduleCatCycleClass_smul K 1 (2 : ℤ) middlePoint middle_cycle
  have hm := detector.hom.map_smul (2 : ℤ)
    (moduleCatCycleClass K 1 middlePoint middle_cycle)
  have h := (congrArg detector.hom hn).trans ((congrArg detector.hom hs).trans hm)
  change detector.hom ((homologyMap double 1).hom middleClass) =
    (2 : ℤ) * detector.hom middleClass at h
  calc
    _ = (2 : ℤ) * detector.hom middleClass := h
    _ = 14 := by rw [middle_value]; norm_num

example : ((s.chainShift 1).normalizedHomologyProjector.f 2).hom (3, (7, 11)) =
    (0, (7, 0)) := by
  rw [← s.normalizedHomologyProjector_chainShift 1]
  change (s.normalizedHomologyProjector.f 1).hom (3, (7, 11)) = (0, (7, 0))
  rw [projector1]
  rfl

example : s.op.unop = s := s.unop_op

private abbrev F := ModuleCat.uliftFunctor.{1, 0} ℤ
example : (F.map (s.normalizedHomologyProjector.f 1)).hom (ULift.up (3, (7, 11))) =
    ULift.up (0, (7, 0)) := by
  rw [projector1]
  rfl

end SplittingThreeTermHomologyTests
