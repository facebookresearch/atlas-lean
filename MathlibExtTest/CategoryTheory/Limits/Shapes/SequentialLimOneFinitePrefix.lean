/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEventuallySplitDifference
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic

/-!
# A nonsurjective finite prefix of a split integer tower

The first transition is zero and every later transition is the identity on the integers.
Sections on the tail beginning at one suffice for vanishing of the difference cokernel.
The candidate section has coordinates π₀, zero and −π₁ at the first three stages. The underlying
sets are Mittag–Leffler and admit compatible sections despite the first nonsurjective map.
A compatible family with coordinates zero, three, three, … retains its nonzero first tail
coordinate under the actual limit–kernel comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.SequentialLimOneFinitePrefix

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private def transition (n : ℕ) : V ⟶ V := if n = 0 then 0 else 𝟙 V
private abbrev A : ℕᵒᵖ ⥤ C := Functor.ofOpSequence (X := fun _ => V) transition
private def π (n : ℕ) : sequentialProduct A ⟶ V := Pi.π (fun n => A.obj (op n)) n
private def tailSection (n : ℕ) (_ : 1 ≤ n) : A.obj (op n) ⟶ A.obj (op (n + 1)) :=
  𝟙 V

private theorem transition_tail (n : ℕ) (hn : 1 ≤ n) :
    A.map (homOfLE (Nat.le_succ n)).op = 𝟙 V := by
  have h : n ≠ 0 := by omega
  have ht : A.map (homOfLE (Nat.le_succ n)).op = transition n :=
    Functor.ofOpSequence_map_homOfLE_succ (C := C) (X := fun _ => V) transition n
  exact ht.trans (by
    simp [transition, h]
    rfl)

private theorem tail_section_law (n : ℕ) (hn : 1 ≤ n) :
    tailSection n hn ≫ A.map (homOfLE (Nat.le_succ n)).op = 𝟙 V := by
  calc
    _ = (𝟙 V) ≫ (𝟙 V) :=
      congrArg (fun f : V ⟶ V => (𝟙 V) ≫ f) (transition_tail n hn)
    _ = 𝟙 V := Category.id_comp _

private def candidate (n : ℕ) : sequentialProduct A ⟶ V :=
  sequentialDifferenceEventuallySectionCoordinate A 1 tailSection n

example : candidate 0 = π 0 := by
  simp only [candidate, sequentialDifferenceEventuallySectionCoordinate, Nat.reduceLT,
    ite_true, Nat.reduceSub, prefixDifferenceCoordinate, zero_comp, add_zero, π]
  rfl

example : candidate 1 = 0 := by
  change sequentialDifferenceEventuallySectionCoordinate A 1 tailSection 1 = 0
  rw [sequentialDifferenceEventuallySectionCoordinate, ite_eq_right (by omega : ¬ 1 < 1)]
  exact forwardDifferenceCoordinate_at_cutoff A 1 tailSection

example : candidate 2 = -π 1 := by
  have hc : sequentialDifferenceSectionCoordinate A
      (extendedTransitionSection A 1 tailSection) 1 = 0 :=
    forwardDifferenceCoordinate_at_cutoff A 1 tailSection
  change sequentialDifferenceEventuallySectionCoordinate A 1 tailSection 2 = -π 1
  rw [sequentialDifferenceEventuallySectionCoordinate, ite_eq_right (by omega : ¬ 2 < 1)]
  rw [sequentialDifferenceSectionCoordinate_succ, hc]
  have he : extendedTransitionSection A 1 tailSection 1 = (𝟙 V) := by
    simp [extendedTransitionSection, tailSection]
    rfl
  rw [he]
  exact (Category.comp_id _).trans (zero_sub (π 1))

example : IsZero (sequentialLimOne A) :=
  isZero_sequentialLimOne_of_eventually_sections A 1 tailSection tail_section_law

private abbrev U : ℕᵒᵖ ⥤ Type := A ⋙ forget C

private theorem tail_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (U.map (homOfLE (Nat.le_succ n)).op) := by
  intro x
  refine ⟨x, ?_⟩
  change (A.map (homOfLE (Nat.le_succ n)).op).hom x = x
  exact congrArg (fun f : V ⟶ V => f.hom x) (transition_tail n hn)

private theorem first_transition_zero :
    A.map (homOfLE (Nat.le_succ 0)).op = (0 : V ⟶ V) := by
  have ht : A.map (homOfLE (Nat.le_succ 0)).op = transition 0 :=
    Functor.ofOpSequence_map_homOfLE_succ (C := C) (X := fun _ => V) transition 0
  exact ht.trans (by
    simp [transition]
    rfl)

example : ¬ Function.Surjective (U.map (homOfLE (Nat.le_succ 0)).op) := by
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  change (A.map (homOfLE (Nat.le_succ 0)).op).hom x = (1 : ℤ) at hx
  have hz : (A.map (homOfLE (Nat.le_succ 0)).op).hom x = 0 :=
    congrArg (fun f : V ⟶ V => f.hom x) first_transition_zero
  have : (0 : ℤ) = 1 := hz.symm.trans hx
  norm_num at this

private theorem underlying_mittag_leffler : U.IsMittagLeffler :=
  U.isMittagLeffler_of_eventually_surjective_transition ⟨1, tail_surjective⟩

example : U.IsMittagLeffler := underlying_mittag_leffler

example : ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m, ∀ k : ℕ, ∀ hmk : m ≤ k,
    Set.range (U.map (homOfLE (hnm.trans hmk)).op) =
      Set.range (U.map (homOfLE hnm).op) :=
  (A.isSequentialMittagLeffler_iff_range_stabilizes).mp underlying_mittag_leffler

example : Nonempty U.sections := by
  letI : ∀ j : ℕᵒᵖ, Nonempty (U.obj j) := fun _ => ⟨(0 : ℤ)⟩
  exact U.nonempty_sections_of_isMittagLeffler underlying_mittag_leffler

private def three : V ⟶ V := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private def leg (n : ℕ) : V ⟶ A.obj (op n) := if n = 0 then 0 else three

private theorem leg_successor (n : ℕ) :
    leg (n + 1) ≫ A.map (homOfLE (Nat.le_succ n)).op = leg n := by
  cases n with
  | zero =>
      have ht := first_transition_zero
      change three ≫ A.map (homOfLE (Nat.le_succ 0)).op = (0 : V ⟶ V)
      exact (congrArg (fun f : V ⟶ V => three ≫ f) ht).trans comp_zero
  | succ n =>
      have ht := transition_tail (n + 1) (by omega)
      change three ≫ A.map (homOfLE (Nat.le_succ (n + 1))).op = three
      exact (congrArg (fun f : V ⟶ V => three ≫ f) ht).trans (Category.comp_id _)

private def compatibleCone : Cone A where
  pt := V
  π := NatTrans.ofOpSequence leg (fun n => by
    change (𝟙 V) ≫ leg n = leg (n + 1) ≫ A.map (homOfLE (Nat.le_succ n)).op
    exact (Category.id_comp _).trans (leg_successor n).symm)

private def liftThree : V ⟶ limit A := limit.lift A compatibleCone

private theorem lift_projection (n : ℕ) : liftThree ≫ limit.π A (op n) = leg n :=
  limit.lift_π compatibleCone (op n)

private def kernelCoordinate (n : ℕ) : V ⟶ V :=
  liftThree ≫ (sequentialLimitKernelIso A).hom ≫ kernel.ι (sequentialDifference A) ≫ π n

private theorem kernel_coordinate (n : ℕ) : kernelCoordinate n = leg n := by
  let e : limit A ≅ kernel (sequentialDifference A) := sequentialLimitKernelIso A
  let k : kernel (sequentialDifference A) ⟶ sequentialProduct A :=
    kernel.ι (sequentialDifference A)
  let L : limit A ⟶ sequentialProduct A := sequentialLimitToProduct A
  let p : sequentialProduct A ⟶ V := π n
  let l : limit A ⟶ V := limit.π A (op n)
  have he : e.hom ≫ k = L := sequentialLimitKernelIso_hom_ι A
  have hp : L ≫ p = l := sequentialLimitToProduct_π A n
  have hs : e.hom ≫ k ≫ p = l :=
    (Category.assoc e.hom k p).symm.trans
      ((congrArg (fun f : limit A ⟶ sequentialProduct A => f ≫ p) he).trans hp)
  have h : liftThree ≫ e.hom ≫ k ≫ p = liftThree ≫ l :=
    congrArg (fun f : limit A ⟶ V => liftThree ≫ f) hs
  exact h.trans (lift_projection n)

example : (kernelCoordinate 0).hom 1 = 0 := by
  rw [kernel_coordinate]
  rfl

example : (kernelCoordinate 1).hom 1 = 3 := by
  rw [kernel_coordinate]
  rfl

example : kernelCoordinate 1 ≠ 0 := by
  intro h
  have hv : (kernelCoordinate 1).hom 1 = (0 : ℤ) :=
    congrArg (fun f : V ⟶ V => f.hom 1) h
  have hc : (kernelCoordinate 1).hom 1 = (3 : ℤ) := by
    rw [kernel_coordinate]
    rfl
  have : (3 : ℤ) = 0 := hc.symm.trans hv
  norm_num at this

end MathlibExtTest.SequentialLimOneFinitePrefix
