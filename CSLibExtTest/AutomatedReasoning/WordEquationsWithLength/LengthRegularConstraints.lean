/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationsWithLength.LengthRegularConstraints

/-! # Tests for length and regular constraints on word equations -/

namespace Cslib.AutomatedReasoning.WordEquationsWithLength

open Binary (signedField)
open Cslib.CookLevin (encodeNatPrefix decodeNatPrefix)

example : decodeNatPrefix (encodeNatPrefix 13 ++ [false, true]) = some (13, [false, true]) :=
  Cslib.CookLevin.decodeNatPrefix_encodeNatPrefix_append _ _
open Cslib.Automata StringConstraints

private def zeroWord : WordEq (Fin 2) (Fin 2) := ⟨[.inr 0], [.inl 0]⟩
private def yLengthOne : LinearExpr 2 := ⟨-1, [(1, 1)]⟩
private def xLengthOne : LinearExpr 2 := ⟨-1, [(0, 1)]⟩

-- Accept the empty word and the single letter 1, but not the single letter 0.
private def nfa : EncodedNFA (Fin 2) := ⟨[3], [3, 7], [((3, 1), 7)], []⟩
private def regY : RegularConstraint 1 2 := ⟨1, [3, 7, 9], nfa, by decide⟩

private def together : ConstrainedWordEquation 1 2 :=
  ⟨zeroWord, some (.system [xLengthOne, yLengthOne]), [regY]⟩

private def bothWords (x y : List (Fin 2)) (i : Fin 2) : List (Fin 2) :=
  if i = 0 then x else y

private theorem bothWords_zero (x y : List (Fin 2)) : bothWords x y 0 = x := rfl
private theorem bothWords_one (x y : List (Fin 2)) : bothWords x y 1 = y := rfl

example : regY.acceptsB (bothWords [0] [1]) = true := by decide +kernel
example : regY.acceptsB (bothWords [1] [0]) = false := by decide +kernel
example : regY.acceptsB (bothWords [0] []) = true := by decide +kernel

example : together.Satisfiable := by
  refine ⟨bothWords [0] [1], rfl, ?_, ?_⟩
  · intro e he
    have h : e = xLengthOne ∨ e = yLengthOne := by simpa [together] using he
    rcases h with rfl | rfl <;> rfl
  · intro r hr
    have h : r = regY := by simpa [together] using hr
    subst r
    exact EncodedNFA.acceptsB_iff.mp (show regY.acceptsB (bothWords [0] [1]) = true by
      decide +kernel)

-- Change only the equation's side, only the relevant length, or only the accepted letter.
example : ¬ together.SatisfiedBy (bothWords [1] [1]) := by
  intro h
  have he : ([1] : List (Fin 2)) = [0] := h.1
  exact (by decide : ([1] : List (Fin 2)) ≠ [0]) he

example : ¬ together.SatisfiedBy (bothWords [0] []) := by
  intro h
  have hl : (-1 : Int) = 0 := h.2.1 yLengthOne (by simp)
  omega

example : ¬ together.SatisfiedBy (bothWords [0] [0]) := by
  intro h
  have hr := h.2.2 regY (by simp [together])
  exact (by decide : regY.acceptsB (bothWords [0] [0]) ≠ true)
    (EncodedNFA.acceptsB_iff.mpr hr)

-- The first equality in a system also matters; a conjunction is not a disjunction.
example : ¬ LengthConstraint.Realize (fun i => (bothWords [] [1] i).length)
    (.system [xLengthOne, yLengthOne]) := by
  intro h
  have hu : (-1 : Int) = 0 := h xLengthOne (by simp)
  omega

example : LengthConstraint.Realize (fun _ => 0) (.system ([] : List (LinearExpr 2))) := by
  simp [LengthConstraint.Realize]

example : LengthConstraint.Realize (fun i => (bothWords [0] [] i).length)
    (.boolean (.and (.atom xLengthOne) (.neg (.atom yLengthOne)))) := by
  change (0 : Int) = 0 ∧ (-1 : Int) ≠ 0
  decide

example : ¬ LengthConstraint.Realize (fun i => (bothWords [0] [1] i).length)
    (.boolean (.and (.atom xLengthOne) (.neg (.atom yLengthOne)))) := by
  change ¬ ((0 : Int) = 0 ∧ ¬ (0 : Int) = 0)
  simp

-- The bound variable is appended; a negative coefficient is not truncated to zero.
private def twiceBound : LinearExpr 2 := ⟨0, [(0, 1), (1, -2)]⟩
private def boundLeFree : LinearExpr 2 := ⟨0, [(1, 1), (0, -1)]⟩
private def sumZero : LinearExpr 2 := ⟨0, [(0, 1), (1, 1)]⟩

example : LengthConstraint.Realize (fun _ : Fin 1 => 4)
    (.presburger (.ex (.equalZero twiceBound))) :=
  ⟨2, rfl⟩

example : ¬ LengthConstraint.Realize (fun _ : Fin 1 => 1)
    (.presburger (.ex (.equalZero twiceBound))) := by
  rintro ⟨j, hj⟩
  have he : (1 : Int) + -2 * (j : Int) = 0 := by
    simpa [Presburger.Realize, twiceBound, LinearExpr.eval, LinearExpr.Holds, Fin.snoc] using hj
  omega

example : ¬ LengthConstraint.Realize (fun _ : Fin 1 => 1)
    (.presburger (.all (.nonpos boundLeFree))) := by
  intro h
  have hf : (1 : Int) ≤ 0 := h 2
  omega

example : ¬ LengthConstraint.Realize (fun _ : Fin 1 => 1)
    (.presburger (.ex (.equalZero sumZero))) := by
  rintro ⟨j, hj⟩
  have he : (1 : Int) + (j : Int) = 0 := by
    simpa [Presburger.Realize, sumZero, LinearExpr.eval, LinearExpr.Holds, Fin.snoc] using hj
  omega

-- Falsity and the Presburger connectives are interpreted, not just encoded.
example : ¬ LengthConstraint.Realize (fun _ : Fin 1 => 3) (.presburger .bot) := id
example : ¬ LengthConstraint.Realize (fun _ : Fin 1 => 3) (.boolean .bot) := id

private def atMostTwo : LinearExpr 1 := ⟨-2, [(0, 1)]⟩
private def isOne : LinearExpr 1 := ⟨-1, [(0, 1)]⟩

example :
    LengthConstraint.Realize (fun _ => 2) (.presburger (.nonpos atMostTwo)) ∧
      LengthConstraint.Realize (fun _ => 0) (.presburger (.nonpos atMostTwo)) ∧
      ¬ LengthConstraint.Realize (fun _ => 3) (.presburger (.nonpos atMostTwo)) := by
  change (0 : Int) ≤ 0 ∧ (-2 : Int) ≤ 0 ∧ ¬ (1 : Int) ≤ 0
  decide

example : LengthConstraint.Realize (fun _ => 3) (.presburger (.neg (.nonpos atMostTwo))) := by
  change ¬ (1 : Int) ≤ 0
  decide

example : ¬ LengthConstraint.Realize (fun _ => 2)
    (.presburger (.and (.nonpos atMostTwo) (.equalZero isOne))) := by
  change ¬ ((0 : Int) ≤ 0 ∧ (1 : Int) = 0)
  decide

-- Every natural bound-variable value is at least the free value minus two.
private def belowShift : LinearExpr 2 := ⟨-2, [(0, 1), (1, -1)]⟩
example : LengthConstraint.Realize (fun _ : Fin 1 => 2)
    (.presburger (.all (.nonpos belowShift))) := by
  intro j
  simp [Presburger.Realize, belowShift, LinearExpr.eval, Fin.snoc]

-- Encoding tests use independent bit strings and actual size differences.
example : signedField (-2) = [true, true, false, true, true, false] := by decide +kernel
example : signedField 2 = [false, true, false, true, true, false] := by decide +kernel
example : (signedField (2 ^ 20)).length = 44 := by decide +kernel

private def unconstrained : ConstrainedWordEquation 0 1 := ⟨⟨[], []⟩, none, []⟩
example : unconstrained.inputSize = 12 := by decide +kernel

private def noUnused : RegularConstraint 1 2 := ⟨1, [3, 7], nfa, by decide⟩

example : (⟨zeroWord, none, [noUnused]⟩ : ConstrainedWordEquation 1 2).inputSize <
    (⟨zeroWord, none, [regY]⟩ : ConstrainedWordEquation 1 2).inputSize := by decide +kernel

private def withCoefficient (k : Int) : ConstrainedWordEquation 0 1 :=
  ⟨⟨[], []⟩, some (.presburger (.ex (.nonpos ⟨0, [(1, k)]⟩))), []⟩

example : (withCoefficient 1).inputSize + 40 = (withCoefficient (2 ^ 20)).inputSize :=
  by decide +kernel

-- All automata must pass. Checking only the first does not suffice.
private def epsOnly : RegularConstraint 1 2 :=
  ⟨1, [3, 7], ⟨[3], [7], [], [(3, 7)]⟩, by decide⟩

example : epsOnly.acceptsB (bothWords [0] []) = true := by decide +kernel
example : epsOnly.acceptsB (bothWords [0] [1]) = false := by decide +kernel

example : ¬ (⟨zeroWord, some (.system [yLengthOne]), [regY, epsOnly]⟩ :
    ConstrainedWordEquation 1 2).SatisfiedBy (bothWords [0] [1]) := by
  intro h
  have hr := h.2.2 epsOnly (by simp)
  exact (by decide : epsOnly.acceptsB (bothWords [0] [1]) ≠ true)
    (EncodedNFA.acceptsB_iff.mpr hr)

-- Sources and accept-only states must be declared even when unreachable.
private def fullNFA : EncodedNFA (Fin 2) := ⟨[0], [3], [((4, 1), 2)], [(5, 1)]⟩

private def fullRegular : RegularConstraint 1 2 :=
  ⟨1, [0, 1, 2, 3, 4, 5, 6], fullNFA, by decide⟩

example : ¬ (∀ s ∈ nfaStateIndices fullNFA, s ∈ ([0, 1, 2, 4, 5, 6] : List Nat)) :=
  by decide +kernel
example : ¬ (∀ s ∈ nfaStateIndices fullNFA, s ∈ ([0, 1, 2, 3, 5, 6] : List Nat)) :=
  by decide +kernel
example : ¬ (∀ s ∈ nfaStateIndices fullNFA, s ∈ ([0, 1, 2, 3, 4, 6] : List Nat)) :=
  by decide +kernel

-- Use literal field codewords, independent of the production element and list encoders.
private def b0 : List Bool := [false]
private def b1 : List Bool := [true, true, false]
private def b2 : List Bool := [true, false, true, true, false]
private def b3 : List Bool := [true, true, true, true, false]
private def b4 : List Bool := [true, false, true, false, true, true, false]
private def b5 : List Bool := [true, true, true, false, true, true, false]
private def b6 : List Bool := [true, false, true, true, true, true, false]
private def b7 : List Bool := [true, true, true, true, true, true, false]

private def affine : LinearExpr 2 := ⟨-2, [(0, 3), (1, -1)]⟩

private def affineBits : List Bool :=
  (true :: b2) ++ b2 ++ b0 ++ (false :: b3) ++ b1 ++ (true :: b1)

private def bitFixture : ConstrainedWordEquation 1 2 :=
  ⟨⟨[.inl 1, .inr 0], [.inr 1, .inl 0]⟩, some (.system [affine]), [fullRegular]⟩

example : bitFixture.encode =
    -- Alphabet, variables, both word sides, then a singleton equality system.
    b2 ++ b0 ++ b1 ++ b2 ++
    b2 ++ (false :: b1) ++ (true :: b0) ++ b2 ++ (true :: b1) ++ (false :: b0) ++
    [true, false] ++ b1 ++ affineBits ++
    -- One regular constraint: variable, seven states, start, accept, two transition lists.
    b1 ++ b1 ++ b7 ++ b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++
    b1 ++ b0 ++ b1 ++ b3 ++ b1 ++ b4 ++ b1 ++ b2 ++ b1 ++ b5 ++ b1 :=
  by decide +kernel

example : Binary.encodeLength (some (.boolean (.and (.atom affine) (.neg .bot)))) =
    [true, true, true, true, false, true] ++ affineBits ++ [true, false, false, false] :=
  by decide +kernel

example : Binary.encodeLength (some (.presburger
    (.all (.ex (.and (.neg .bot) (.equalZero affine)))))) =
    [false, true, true, false, true, true, true, false, true, false, false] ++
      [false, true, true, false, false, false, false, false, true] ++ affineBits :=
  by decide +kernel

example : Binary.encodePresburger (.nonpos affine) = [false, true, false] ++ affineBits :=
  by decide +kernel

end Cslib.AutomatedReasoning.WordEquationsWithLength
