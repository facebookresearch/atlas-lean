/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationOrder

namespace MetaMathlibExt
namespace dumontThomasOrderTests

private def twice : Unit → List Unit := fun _ => [(), ()]
private def constantWord : ℤ → Unit := fun _ => ()
private def tailPairs (d : ℕ → ℕ) (i : ℕ) : List Unit × Unit := (List.replicate (d i) (), ())

private theorem twice_length (a : Unit) : (twice a).length = 2 := rfl

private theorem constantWord_period_one : IsTwoSidedPeriodicPoint twice constantWord 1 :=
  IsTwoSidedPeriodicPoint.of_prefix_suffix (by decide)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

private theorem twice_iterate (j : ℕ) (w : List Unit) :
    morphIterate twice j w = List.replicate (2 ^ j * w.length) () :=
  List.eq_replicate_iff.mpr ⟨morphIterate_length_of_uniform twice_length j w,
    fun a _ => Subsingleton.elim a ()⟩

private theorem binary_admissible (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (k : ℕ) :
    IsLetterAdmissibleSequence twice () (tailPairs d) k := by
  have hpre (i : ℕ) : (tailPairs d i).1 ++ [(tailPairs d i).2] <+: [(), ()] := by
    have h := hd i
    by_cases hz : d i = 0
    · simp [tailPairs, hz]
    · have ho : d i = 1 := by omega
      simp [tailPairs, ho]
  exact IsLetterAdmissibleSequence.of_top_prefix
    (IsAdmissibleSequence.of_prefixes fun i _ => hpre i) (hpre k)

-- These finite witnesses check the positive prefix and negative offset directly.
private theorem rep_four : IsDumontThomasRep twice constantWord 1 4 [0, 1, 0, 0] := by
  let d : ℕ → ℕ := fun i => if i = 2 then 1 else 0
  exact IsDumontThomasRep.of_pos (η := twice) (u := constantWord) (p := 1) (N := 4) (k := 3)
    (s := tailPairs d) (by decide) (by decide)
    (binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2) (by decide)
    (by simp only [twice_iterate]; decide)

private theorem rep_five : IsDumontThomasRep twice constantWord 1 5 [0, 1, 0, 1] := by
  let d : ℕ → ℕ := fun i => if i = 2 ∨ i = 0 then 1 else 0
  exact IsDumontThomasRep.of_pos (η := twice) (u := constantWord) (p := 1) (N := 5) (k := 3)
    (s := tailPairs d) (by decide) (by decide)
    (binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2) (by decide)
    (by simp only [twice_iterate]; decide)

private theorem rep_neg_five : IsDumontThomasRep twice constantWord 1 (-5) [1, 0, 1, 1] := by
  let d : ℕ → ℕ := fun i => if i < 2 then 1 else 0
  have h := IsDumontThomasRep.of_neg_offset (k := 3) constantWord_period_one
    (by decide) (by decide) (binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2)
    (by simp only [twice_iterate]; decide) (by simp only [twice_iterate]; decide)
  simp only [twice_iterate] at h
  exact h

private theorem rep_neg_four : IsDumontThomasRep twice constantWord 1 (-4) [1, 0, 0] := by
  have h := IsDumontThomasRep.of_neg_offset (k := 2) constantWord_period_one
    (by decide) (by decide) (binary_admissible (fun _ => 0) (fun _ => by decide) 1)
    (by simp only [twice_iterate]; decide) (by simp only [twice_iterate]; decide)
  simp only [twice_iterate] at h
  exact h

-- Check an equal-length lexicographic comparison and a reversed-length comparison.
example : ComplementRadixLT [0, 1, 0, 0] [0, 1, 0, 1] :=
  Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl,
    List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel Nat.zero_lt_one)))⟩⟩)
example : ComplementRadixLT [1, 0, 1, 1] [1, 0, 0] :=
  Or.inr (Or.inr ⟨rfl, rfl, Or.inl (by decide)⟩)

example (hu : IsPeriodicPointWithGrowingSeed twice constantWord 1) :
    ComplementRadixLT [0, 1, 0, 0] [0, 1, 0, 1] :=
  dumontThomasRep_strictMono twice constantWord 1 hu 4 5 _ _ rep_four rep_five (by decide)

example (hu : IsPeriodicPointWithGrowingSeed twice constantWord 1) :
    ComplementRadixLT [1, 0, 1, 1] [1, 0, 0] :=
  dumontThomasRep_strictMono twice constantWord 1 hu (-5) (-4) _ _
    rep_neg_five rep_neg_four (by decide)

example : IsDumontThomasRep twice constantWord 1 0 [0] ∧
    IsDumontThomasRep twice constantWord 1 (-1) [1] :=
  ⟨isDumontThomasRep_zero _ _ _, isDumontThomasRep_neg_one _ _ _⟩

-- One right-seed step selects the second letter, so the expanded prefix has length one.
example : IsDumontThomasRep twice constantWord 1 1 [0, 1] :=
  IsDumontThomasRep.of_pos (η := twice) (u := constantWord) (p := 1) (N := 1) (k := 1)
    (s := tailPairs fun _ => 1) (by decide) (by decide)
    (binary_admissible (fun _ => 1) (fun _ => by decide) 0) (by decide)
    (by simp only [twice_iterate]; decide)

-- One left-seed step selects the first letter: the offset is zero minus two.
example : IsDumontThomasRep twice constantWord 1 (-2) [1, 0] := by
  have h := IsDumontThomasRep.of_neg_offset (k := 1) constantWord_period_one
    (by decide) (by decide) (binary_admissible (fun _ => 0) (fun _ => by decide) 0)
    (by simp only [twice_iterate]; decide) (by simp only [twice_iterate]; decide)
  simp only [twice_iterate] at h
  exact h

-- Check rejection of the empty word, both padded signs, and a nonbinary digit.
example : ([] : List ℕ) ∉ dumontThomasLanguage twice constantWord 1 ∧
    [0, 0, 1] ∉ dumontThomasLanguage twice constantWord 1 ∧
    [1, 1, 0] ∉ dumontThomasLanguage twice constantWord 1 ∧
    [0, 2] ∉ dumontThomasLanguage twice constantWord 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hrun := ((mem_dumontThomasLanguage _ _ _ _).mp h).2.1
    simp [seedAutomaton_nil] at hrun
  · intro h
    exact ((mem_dumontThomasLanguage _ _ _ _).mp h).2.2.1 (by decide)
  · intro h
    have hprefix := ((mem_dumontThomasLanguage _ _ _ _).mp h).2.2.2
    have hlast : lastLetterDigits twice 1 (constantWord (-1)) = [1] := by
      have himage : (twice (constantWord (-1))).getLast? = some () := rfl
      rw [lastLetterDigits_succ_of_getLast? twice 0 _ _ himage, lastLetterDigits_zero,
        twice_length]
    rw [hlast] at hprefix
    exact hprefix (by decide)
  · intro h
    have hrun := ((mem_dumontThomasLanguage _ _ _ _).mp h).2.1
    rw [seedAutomaton_zero_cons, substitutionAutomaton_cons] at hrun
    have himage : (twice (constantWord 0))[2]? = none := rfl
    simp [himage] at hrun

example : ¬ IsDumontThomasRep twice constantWord 1 3 [1, 0, 1] := by
  intro h
  have hv := h.twosComplementValue_eq_of_uniform_two twice_length
  rw [twosComplementValue_examples.2.2.1] at hv
  omega

-- Clients exercise both directions of the new characterization.
example : twosComplementValue [1, 0, 1, 1] = -5 :=
  ((dumontThomasRep_uniform_two_iff_twosComplement twice twice_length constantWord
    constantWord_period_one (-5) _).mp rep_neg_five).2.2.2.2

example : IsDumontThomasRep twice constantWord 1 3 [0, 1, 1] := by
  apply (dumontThomasRep_uniform_two_iff_twosComplement twice twice_length constantWord
    constantWord_period_one 3 _).mpr
  exact ⟨by decide, by simp, by decide, by decide, twosComplementValue_examples.2.2.2⟩

end dumontThomasOrderTests
end MetaMathlibExt
