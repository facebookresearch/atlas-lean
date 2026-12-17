/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BinaryCoordinateSweep
import MathlibExt.RepresentationTheory.FourierTransformFiniteGroup
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FinCases

open ProbabilityTheory ProbabilityTheory.BinaryCoordinateSweep
open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup (fourier)
open scoped ENNReal

-- In dimension zero there is just one empty table and it realizes the identity.
example : sweepLaw ([] : List (Fin 0)) 1 = 1 := by
  rw [sweepLaw_apply]
  simp [Equiv.Perm.one_def]

private abbrev OneBitOther := {i : Fin 1 // i ≠ (0 : Fin 1)} → Bool

private instance : IsEmpty {i : Fin 1 // i ≠ (0 : Fin 1)} :=
  ⟨fun i ↦ i.property (Fin.ext (by have hi := i.val.isLt; omega))⟩

private instance : Unique OneBitOther where
  default := fun _ ↦ false
  uniq _ := funext fun i ↦ isEmptyElim i

private abbrev OneBitSwitches :=
  (k : Fin ([0] : List (Fin 1)).length) →
    ({i : Fin 1 // i ≠ ([0] : List (Fin 1))[k]} → Bool) → Equiv.Perm Bool

private def oneBitRelabel : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique _ _

private theorem one_bit_mass (p : Equiv.Perm Bool) :
    sweepLaw ([0] : List (Fin 1)) (oneBitRelabel.symm.permCongr p) = (2 : ℝ≥0∞)⁻¹ := by
  let c : OneBitSwitches := fun _ _ ↦ p
  have hcard : Fintype.card OneBitSwitches = 2 := by
    let u : Unique (Fin ([0] : List (Fin 1)).length) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.card_congr (@Equiv.piUnique _ u (fun k ↦
      ({i : Fin 1 // i ≠ ([0] : List (Fin 1))[k]} → Bool) → Equiv.Perm Bool))]
    change Fintype.card (OneBitOther → Equiv.Perm Bool) = 2
    rw [Fintype.card_congr (Equiv.funUnique OneBitOther _), Fintype.card_perm, Fintype.card_bool]
    rfl
  rw [sweepLaw_apply, tsum_eq_single c]
  · rw [ite_eq_left (by
      apply Equiv.ext
      intro x
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)]
    rw [hcard]
    rfl
  · intro s hs
    apply ite_eq_right
    intro h
    apply hs
    ext i y b
    have hi : i = 0 := Fin.ext (by
      change i.val = 0
      have hi : i.val < 1 := i.isLt
      omega)
    subst i
    have hy : y = (fun _ : {i : Fin 1 // i ≠ 0} ↦ b) := by
      funext z
      change {i : Fin 1 // i ≠ 0} at z
      exact isEmptyElim z
    rw [hy]
    exact (congrArg (fun τ : Equiv.Perm (Fin 1 → Bool) ↦ τ (fun _ ↦ b) 0) h).symm

example : sweepLaw ([0] : List (Fin 1)) 1 = (2 : ℝ≥0∞)⁻¹ := by
  simpa only [Equiv.permCongr_refl, Equiv.Perm.one_def] using one_bit_mass (Equiv.refl Bool)

example : sweepLaw ([0] : List (Fin 1)) (oneBitRelabel.symm.permCongr (Equiv.swap false true)) =
    (2 : ℝ≥0∞)⁻¹ :=
  one_bit_mass (Equiv.swap false true)

-- Two occurrences of coordinate 0 may choose different switches: one flips and one does not.
example : oneBitRelabel.symm.permCongr (Equiv.swap false true) ∈
    (sweepLaw ([0, 0] : List (Fin 1))).support := by
  rw [PMF.mem_support_iff, sweepLaw_apply, Ne, tsum_eq_zero_iff, not_forall]
  refine ⟨fun k _ ↦ if k.val = 0 then Equiv.swap false true else 1, ?_⟩
  rw [ite_eq_left (by
    apply Equiv.ext
    intro x
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)]
  simp

private def word (a b : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then a else b

-- Flip bit 0 when bit 1 is true, then flip bit 1 when bit 0 is true.
private def cycle : Equiv.Perm (Fin 2 → Bool) :=
  (Equiv.swap (word false true) (word true true)).trans
    (Equiv.swap (word true false) (word true true))

private theorem word_eta (x : Fin 2 → Bool) : word (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

example : cycle ∈ (sweepLaw ([0, 1] : List (Fin 2))).support := by
  rw [PMF.mem_support_iff, sweepLaw_apply, Ne, tsum_eq_zero_iff, not_forall]
  refine ⟨fun k y ↦ if y ⟨([0, 1] : List (Fin 2))[k] + 1, ?_⟩ then
    Equiv.swap false true else 1, ?_⟩
  · fin_cases k <;> decide
  · rw [ite_eq_left (by
      apply Equiv.ext
      intro x
      rw [← word_eta x]
      cases x 0 <;> cases x 1 <;> funext i <;> fin_cases i <;> decide +kernel)]
    simp

-- In the reversed order, the second bits of 00 and 01 must remain distinct: they are
-- transformed by the same first-layer two-point permutation, and the last layer changes bit 0.
example : cycle ∉ (sweepLaw ([1, 0] : List (Fin 2))).support := by
  rw [PMF.mem_support_iff, sweepLaw_apply, Ne, tsum_eq_zero_iff, Classical.not_not]
  intro s
  apply ite_eq_right
  intro hs
  have h0 := (congrArg (fun τ : Equiv.Perm (Fin 2 → Bool) ↦ τ (word false false) 1) hs).symm
  have h1 := (congrArg (fun τ : Equiv.Perm (Fin 2 → Bool) ↦ τ (word false true) 1) hs).symm
  have h00 : cycle (word false false) 1 = false := by decide
  have h01 : cycle (word false true) 1 = false := by decide
  rw [h00] at h0
  rw [h01] at h1
  change (s 0 (fun i : {i : Fin 2 // i ≠ 1} ↦ word false false i)) false = false at h0
  change (s 0 (fun i : {i : Fin 2 // i ≠ 1} ↦ word false true i)) true = false at h1
  have h : (fun i : {i : Fin 2 // i ≠ 1} ↦ word false true i) =
      (fun i : {i : Fin 2 // i ≠ 1} ↦ word false false i) := by
    funext ⟨i, hi⟩
    change i ≠ 1 at hi
    have h' : i = 0 := by fin_cases i <;> first | rfl | exact (hi rfl).elim
    simp [word, h']
  rw [h] at h1
  have hf : false = true := (s 0 _).injective (h0.trans h1.symm)
  cases hf

-- One marked card has two possible images in dimension one. Test one actual mass,
-- by reindexing the one-layer coin table by the permutation of its only fiber.
private def oneMark (b : Bool) : Fin 1 ↪ (Fin 1 → Bool) :=
  ⟨fun _ _ ↦ b, fun _ _ _ ↦ Subsingleton.elim _ _⟩

example : ((sweepLaw ([0] : List (Fin 1))).map (fun p ↦ (oneMark false).trans p.toEmbedding))
    (oneMark true) = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single (oneBitRelabel.symm.permCongr (Equiv.swap false true))]
  · rw [show oneMark true =
        (oneMark false).trans (oneBitRelabel.symm.permCongr (Equiv.swap false true)).toEmbedding by
      ext i j
      rfl, ite_eq_left rfl, one_bit_mass]
  · intro p hp
    apply ite_eq_right
    intro h
    apply hp
    have h0 := congrArg (fun x : Fin 1 ↪ (Fin 1 → Bool) ↦ x 0 0) h
    apply Equiv.ext
    intro x
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hx : x = fun _ ↦ x 0 := funext fun j ↦ congrArg x (Subsingleton.elim j 0)
    by_cases hb : x 0 = false
    · rw [hx, hb]
      exact h0.symm
    · have hx1 : x 0 = true := Bool.eq_true_of_ne_false hb
      rw [hx, hx1]
      change p (fun _ ↦ true) 0 = false
      have hn : p (fun _ ↦ true) 0 ≠ true := by
        intro hh
        have hEq : p (fun _ ↦ true) = p (fun _ ↦ false) := by
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          exact hh.trans h0
        have hf : true = false := congrFun (p.injective hEq) 0
        cases hf
      exact Bool.eq_false_of_ne_true hn

-- Distinct endpoint frames need not transport the identity to the identity.
example : ((sweepLaw ([] : List (Fin 1))).map
    (fun p ↦ (oneBitRelabel.symm.trans p).trans (oneBitRelabel.trans (Equiv.swap false true)))) =
    PMF.pure (Equiv.swap false true) := by
  have hnil : sweepLaw ([] : List (Fin 1)) = PMF.pure (Equiv.refl _) := PMF.map_const _ _
  rw [hnil, PMF.pure_map]
  congr 1

-- Client: use the marked-list frame theorem with different endpoint identifications.
example (x : Fin 1 ↪ Bool) :
    ((sweepLaw ([0] : List (Fin 1))).map
        (fun p ↦ (oneBitRelabel.symm.trans p).trans (oneBitRelabel.trans (Equiv.swap false true)))).map
        (fun p ↦ x.trans p.toEmbedding) =
      ((sweepLaw ([0] : List (Fin 1))).map
        (fun p ↦ (x.trans oneBitRelabel.symm.toEmbedding).trans p.toEmbedding)).map
        (fun y ↦ y.trans (oneBitRelabel.trans (Equiv.swap false true)).toEmbedding) :=
  map_sweepLaw_marked_frame [0] oneBitRelabel (oneBitRelabel.trans (Equiv.swap false true)) x

-- The same full law can be averaged at a representation of the slot permutation group.
noncomputable example (ρ : Representation ℂ (Equiv.Perm (Fin 2 → Bool)) ℂ) : Module.End ℂ ℂ :=
  fourier ρ (fun p ↦ (((sweepLaw ([0, 1] : List (Fin 2))) p).toReal : ℂ))

-- A transition kernel on marked lists, not on full permutations.
noncomputable example [MeasurableSpace (Fin 1 ↪ (Fin 2 → Bool))]
    [MeasurableSingletonClass (Fin 1 ↪ (Fin 2 → Bool))] :
    Kernel (Fin 1 ↪ (Fin 2 → Bool)) (Fin 1 ↪ (Fin 2 → Bool)) :=
  Kernel.ofFunOfCountable fun x ↦
    ((sweepLaw ([0, 1] : List (Fin 2))).map (fun p ↦ x.trans p.toEmbedding)).toMeasure
