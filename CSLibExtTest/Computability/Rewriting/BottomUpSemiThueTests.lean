/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Rewriting.BottomUpSemiThue

@[expose] public section

/-!
# Tests for bottom-up semi-Thue systems
-/

set_option autoImplicit false

open Cslib Cslib.Decidability.Rewriting

namespace CSLibExtTest.Computability.Rewriting.BottomUpSemiThue

/-! ### Marked words and marked steps -/

/-- An unmarked word is the marked word with all marks `0`, the mark of `#` included. -/
example : MarkedWord.ofWord [5, 6] = ⟨[(5, 0), (6, 0)], 0⟩ ∧
    (MarkedWord.ofWord [5, 6]).marks = [0, 0, 0] :=
  ⟨rfl, rfl⟩

/-- `z̄ ⊙ M` replaces each mark, the mark of `#` included, by its maximum with `M`. -/
example : (⟨[(5, 0), (6, 3)], 2⟩ : MarkedWord ℕ).raise 1 = ⟨[(5, 1), (6, 3)], 2⟩ := rfl

/-- The marked step `x̄ ū z̄ = 0² 1⁰ 2¹ #¹ ↦ 0² 7⁰ 2³ #³` with the rule `1 → 7`: the bound is one
plus the largest mark of `x̄ ū`, the letters of `v` get mark `0` and the marks of `z̄` are raised to
the bound. -/
example : let m : MarkedStep ℕ := ⟨[(0, 2)], [(1, 0)], [7], ⟨[(2, 1)], 1⟩⟩
    m.rule = ([1], [7]) ∧ m.bound = 3 ∧ m.source = ⟨[(0, 2), (1, 0), (2, 1)], 1⟩ ∧
      m.target = ⟨[(0, 2), (7, 0), (2, 3)], 3⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With `x̄ ū` empty the bound is `1` (`max ∅ = 0`), and a rule with empty right side erases its
factor. -/
example : (⟨[], [], [7], ⟨[(2, 0)], 0⟩⟩ : MarkedStep ℕ).bound = 1 ∧
    (⟨[], [], [7], ⟨[(2, 0)], 0⟩⟩ : MarkedStep ℕ).target = ⟨[(7, 0), (2, 1)], 1⟩ ∧
    (⟨[(0, 0)], [(1, 4)], [], ⟨[(2, 4)], 4⟩⟩ : MarkedStep ℕ).target = ⟨[(0, 0), (2, 5)], 5⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- A marked step whose factor starts with a letter of mark `0` is weakly bottom-up, whatever the
other marks of the factor. -/
example : (⟨[(0, 0)], [(1, 0), (2, 5)], [], ⟨[], 5⟩⟩ : MarkedStep ℕ).IsWeaklyBottomUp := rfl

/-- A marked step whose factor starts with a letter of positive mark is not weakly bottom-up. -/
example : ¬(⟨[], [(1, 1)], [3], ⟨[], 1⟩⟩ : MarkedStep ℕ).IsWeaklyBottomUp := by
  simp [MarkedStep.IsWeaklyBottomUp]

/-- A step with an empty left side is weakly bottom-up exactly when the letters before it have
mark `0`. -/
example : (⟨[(0, 0)], [], [3], ⟨[(1, 2)], 2⟩⟩ : MarkedStep ℕ).IsWeaklyBottomUp ∧
    ¬(⟨[(0, 1)], [], [3], ⟨[], 1⟩⟩ : MarkedStep ℕ).IsWeaklyBottomUp := by
  simp [MarkedStep.IsWeaklyBottomUp]

/-- `stepAt` splits a marked word at the position of a step: `0⁰ | 1⁰ | 2¹ #¹` at position `1`
for the rule `1 → 55`. -/
example : (MarkedWord.stepAt ⟨[(0, 0), (1, 0), (2, 1)], 1⟩ (1, ([1], [5, 5]))) =
    ⟨[(0, 0)], [(1, 0)], [5, 5], ⟨[(2, 1)], 1⟩⟩ := rfl

/-! ### Steps with their positions -/

/-- The rule `1 → 55` rewrites `012` at position `1` into `0552`. -/
example : (rewriteLTS [([1], [5, 5])]).Tr [0, 1, 2] (1, ([1], [5, 5])) [0, 5, 5, 2] :=
  ⟨by simp, [0], [2], rfl, rfl, rfl⟩

/-- The position is part of the step: `012` has no factor `1` at position `0`. -/
example (w : List ℕ) : ¬(rewriteLTS [([1], [5, 5])]).Tr [0, 1, 2] (0, ([1], [5, 5])) w := by
  rintro ⟨-, x, y, hx, hw, -⟩
  rw [List.length_eq_zero_iff.mp hx] at hw
  simp at hw

/-! ### The innermost derivation of the source -/

/-- The rules `fg → gf` and `gf → h`, with `f = 0`, `g = 1` and `h = 2`. -/
abbrev innermostRules : List (Rule ℕ) := [([0, 1], [1, 0]), ([1, 0], [2])]

/-- The steps of the derivation `fggg → gfgg → ggfg → gggf`. -/
abbrev innermostSteps : List (ℕ × Rule ℕ) :=
  [(0, ([0, 1], [1, 0])), (1, ([0, 1], [1, 0])), (2, ([0, 1], [1, 0]))]

/-- The steps lead from `fggg` to `gggf`. -/
example : (rewriteLTS innermostRules).MTr [0, 1, 1, 1] innermostSteps [1, 1, 1, 0] :=
  .stepL ⟨by simp, [], [1, 1], rfl, rfl, rfl⟩ <| .stepL ⟨by simp, [1], [1], rfl, rfl, rfl⟩ <|
    .stepL ⟨by simp, [1, 1], [], rfl, rfl, rfl⟩ .refl

/-- The marked words of the derivation, as in the source: `fggg#`, `gfg¹g¹#¹`, `ggfg²#²` and
`gggf#³`. -/
theorem markedWords_innermost :
    (MarkedWord.ofWord [0, 1, 1, 1]).markedWords innermostSteps =
      [⟨[(0, 0), (1, 0), (1, 0), (1, 0)], 0⟩, ⟨[(1, 0), (0, 0), (1, 1), (1, 1)], 1⟩,
        ⟨[(1, 0), (1, 0), (0, 0), (1, 2)], 2⟩, ⟨[(1, 0), (1, 0), (1, 0), (0, 0)], 3⟩] := rfl

/-- The marked steps of the derivation: each rewrites a factor `f⁰ gᵐ`. -/
theorem markedSteps_innermost :
    (MarkedWord.ofWord [0, 1, 1, 1]).markedSteps innermostSteps =
      [⟨[], [(0, 0), (1, 0)], [1, 0], ⟨[(1, 0), (1, 0)], 0⟩⟩,
        ⟨[(1, 0)], [(0, 0), (1, 1)], [1, 0], ⟨[(1, 1)], 1⟩⟩,
        ⟨[(1, 0), (1, 0)], [(0, 0), (1, 2)], [1, 0], ⟨[], 2⟩⟩] := rfl

/-- The derivation is weakly bottom-up. -/
theorem isWeaklyBottomUpDerivation_innermost :
    IsWeaklyBottomUpDerivation [0, 1, 1, 1] innermostSteps := by
  intro m hm
  rw [markedSteps_innermost] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

/-- It is `bu(3)` and `bu⁻(3)`, but neither `bu(2)` nor `bu⁻(2)`. -/
example : IsBuDerivation 3 [0, 1, 1, 1] innermostSteps ∧
    ¬IsBuDerivation 2 [0, 1, 1, 1] innermostSteps ∧
    IsBuMinusDerivation 3 [0, 1, 1, 1] innermostSteps ∧
    ¬IsBuMinusDerivation 2 [0, 1, 1, 1] innermostSteps := by
  refine ⟨⟨isWeaklyBottomUpDerivation_innermost, ?_⟩, fun h ↦ ?_,
    ⟨isWeaklyBottomUpDerivation_innermost, ?_⟩, fun h ↦ ?_⟩
  · rw [markedWords_innermost]; decide
  · have := h.2 ⟨[(1, 0), (1, 0), (1, 0), (0, 0)], 3⟩ (by rw [markedWords_innermost]; simp) 3
      (by simp [MarkedWord.marks])
    exact absurd this (by decide)
  · rw [markedSteps_innermost]; decide
  · have := h.2 ⟨[(1, 0), (1, 0)], [(0, 0), (1, 2)], [1, 0], ⟨[], 2⟩⟩
      (by rw [markedSteps_innermost]; simp) (1, 2) (by simp)
    exact absurd this (by decide)

/-! ### Bottom-up systems -/

/-- Without rules, every derivation is trivial, so the empty system is `BU(1)`. -/
example : IsBU 1 ([] : List (Rule ℕ)) ∧ IsBottomUp ([] : List (Rule ℕ)) := by
  have h : IsBU 1 ([] : List (Rule ℕ)) := by
    intro s t hst
    have : s = t := by
      induction hst with
      | refl => rfl
      | tail _ hs _ => obtain ⟨_, _, hr⟩ := hs; simp at hr
    subst this
    refine ⟨[], .refl, fun m hm ↦ by simp at hm, fun w hw j hj ↦ ?_⟩
    simp only [MarkedWord.markedWords_nil, List.mem_singleton] at hw
    subst hw
    simp only [MarkedWord.ofWord, MarkedWord.marks, List.map_map, List.mem_append, List.mem_map,
      List.mem_singleton] at hj
    rcases hj with ⟨_, -, rfl⟩ | rfl <;> simp
  exact ⟨h, 1, h⟩

/-- The rules `a → d` and `db → c` of the page's example, with `a = 0`, `b = 1`, `c = 2` and
`d = 3`. -/
abbrev exampleRules : List (Rule ℕ) := [([0], [3]), ([3, 1], [2])]

/-- From `ab`, the only step is `a → d` at position `0`. -/
theorem tr_ab {μ : ℕ × Rule ℕ} {w : List ℕ} (h : (rewriteLTS exampleRules).Tr [0, 1] μ w) :
    μ = (0, ([0], [3])) ∧ w = [3, 1] := by
  obtain ⟨p, l, r⟩ := μ
  obtain ⟨hmem, hle, hfac, rfl⟩ := rewriteLTS_tr_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p with _ | _ | p <;>
    simp at hle hfac ⊢

/-- From `db`, the only step is `db → c` at position `0`. -/
theorem tr_db {μ : ℕ × Rule ℕ} {w : List ℕ} (h : (rewriteLTS exampleRules).Tr [3, 1] μ w) :
    μ = (0, ([3, 1], [2])) ∧ w = [2] := by
  obtain ⟨p, l, r⟩ := μ
  obtain ⟨hmem, hle, hfac, rfl⟩ := rewriteLTS_tr_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p with _ | _ | p <;>
    simp at hle hfac ⊢

/-- No step applies to `c`. -/
theorem not_tr_c {μ : ℕ × Rule ℕ} {w : List ℕ} : ¬(rewriteLTS exampleRules).Tr [2] μ w := by
  obtain ⟨p, l, r⟩ := μ
  intro h
  obtain ⟨hmem, hle, hfac, -⟩ := rewriteLTS_tr_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p with _ | _ | p <;>
    simp at hle hfac

/-- The system of the page's example is not `BU(1)`, nor `BU⁻(1)`: its only derivation from
`ab` to `c` is not `bu(1)`. -/
example : ¬IsBU 1 exampleRules ∧ ¬IsBUMinus 1 exampleRules := by
  have hex := isWeaklyBottomUpDerivation_and_not_isBuDerivation_one 0 1 2 3
  have hnot : ¬IsBU 1 exampleRules := by
    intro h
    obtain ⟨τ, hτ, hbu⟩ := h [0, 1] [2] (derives_iff_exists_mTr.mpr ⟨_, hex.1⟩)
    rcases hτ with _ | ⟨h₁, hτ⟩
    obtain ⟨rfl, rfl⟩ := tr_ab h₁
    rcases hτ with _ | ⟨h₂, hτ⟩
    obtain ⟨rfl, rfl⟩ := tr_db h₂
    rcases hτ with _ | ⟨h₃, -⟩
    · exact hex.2.2.2 hbu
    · exact not_tr_c h₃
  exact ⟨hnot, (isBU_iff_isBUMinus 1 exampleRules).not.mp hnot⟩

/-! ### Length-increasing and left-basic systems -/

/-- `1 → 55` is length-increasing; `12 → 5` is not. -/
example : LengthIncreasing [([1], [5, 5])] ∧ ¬LengthIncreasing [([1], [5, 5]), ([1, 2], [5])] := by
  simp [LengthIncreasing]

/-- A system whose right sides are empty, here `01 → ε` and `10 → ε`, is left-basic. -/
example : LeftBasic [([0, 1], []), ([1, 0], [])] where
  embed r hr r' hr' x y h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp at h
  overlap r hr _ _ x y _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp

/-- Condition C1 fails for `0 → 10`: its right side contains its left side `0` after `1`. -/
example : ¬LeftBasic [([0], [1, 0])] := fun h ↦ by
  have := h.embed _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) [1] [] rfl
  simp at this

/-- The rules `0 → 12` and `31 → 4` satisfy condition C1 but not C2: the left side `31` overlaps
the right side `12` from the left and ends inside it. -/
example : (∀ r ∈ [([0], [1, 2]), ([3, 1], [4])], ∀ r' ∈ [([0], [1, 2]), ([3, 1], [4])],
      ∀ x y : List ℕ, r.2 = x ++ r'.1 ++ y → x = [] ∧ y = []) ∧
    ¬LeftBasic [([0], [1, 2]), ([3, 1], [4])] := by
  refine ⟨fun r hr r' hr' x y h ↦ ?_, fun h ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
      rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, x⟩⟩⟩ <;> simp at h
  · have := h.overlap ([0], [1, 2]) (by simp) ([3, 1], [4]) (by simp) [3] [2] rfl
    simp at this

end CSLibExtTest.Computability.Rewriting.BottomUpSemiThue
