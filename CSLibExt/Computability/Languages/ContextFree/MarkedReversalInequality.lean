/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-! # Inequality across a reversal marker -/

@[expose] public section

namespace Cslib.Language

local notation "S" => Symbol.nonterminal (T := Option Bool) false
local notation "B" => Symbol.nonterminal (T := Option Bool) true
local notation "sep" => Symbol.terminal (N := Bool) (T := Option Bool) none
local notation "bit(" t ")" => Symbol.terminal (N := Bool) (some t)

/-- **Binary inequality with a reversed second field.** This language consists of $x\#y^R$ for
unequal binary words $x,y$, not necessarily of equal length. The marker is `none`; `some`
embeds the binary letters into the terminal alphabet.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the language x#y^R of unequal binary fields x ≠ y, separated by the marker #, with the
second reversed, and asks for a grammar; the encoding over `Option Bool`, with `none` for #, is
defined here. -/
def markedReversalInequality : Language (Option Bool) :=
  {w | ∃ x y : List Bool, x ≠ y ∧ w = x.map some ++ none :: y.reverse.map some}

/-- **Grammar for a marked reversal mismatch.** For each bit $t$, with opposite bit $\bar t$,
use $S\to tSt\mid tB\#B\bar t\mid tB\#\mid\#Bt$ and $B\to tB$. There is also the
production $B\to\varepsilon$. The initial symbol is $S$.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for a grammar but does not supply its production rules. This grammar is constructed here. -/
abbrev markedReversalGrammar : ContextFreeGrammar (Option Bool) where
  NT := Bool
  initial := false
  rules := insert ⟨true, []⟩ (Finset.univ.biUnion fun t : Bool =>
    {⟨true, [bit(t), B]⟩, ⟨false, [bit(t), S, bit(t)]⟩, ⟨false, [bit(t), B, sep, B, bit(!t)]⟩,
      ⟨false, [bit(t), B, sep]⟩, ⟨false, [sep, B, bit(t)]⟩})

private def encode (x y : List Bool) : List (Option Bool) :=
  x.map some ++ none :: y.reverse.map some

private theorem around (a b : Bool) (x y : List Bool) :
    encode (a :: x) (b :: y) = some a :: (encode x y ++ [some b]) := by
  simp [encode, List.append_assoc]

private def interp : Bool → Language (Option Bool)
  | false => markedReversalInequality
  | true => {w | ∃ x : List Bool, w = x.map some}

private theorem sound : IsValuation markedReversalGrammar interp := by
  intro r hr
  simp only [markedReversalGrammar, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_univ, true_and] at hr
  rcases hr with rfl | ⟨t, rfl | rfl | rfl | rfl | rfl⟩
  · rintro w (rfl : w = [])
    exact ⟨[], rfl⟩
  · intro w hw
    change w ∈ ({[some t]} : Language (Option Bool)) * (interp true * 1) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, ⟨x, rfl⟩, rfl⟩ := Language.mem_mul.mp hw
    exact ⟨t :: x, rfl⟩
  · intro w hw
    change w ∈ ({[some t]} : Language (Option Bool)) * (interp false * ({[some t]} * 1)) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, h, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨_, ⟨x, y, hne, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp h
    exact ⟨t :: x, t :: y, fun he => hne (List.cons.inj he).2, (around t t x y).symm⟩
  · intro w hw
    change w ∈ ({[some t]} : Language (Option Bool)) *
      (interp true * ({[none]} * (interp true * ({[some (!t)]} * 1)))) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, h₁, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨_, ⟨x, rfl⟩, _, h₂, rfl⟩ := Language.mem_mul.mp h₁
    obtain ⟨_, rfl, _, h₃, rfl⟩ := Language.mem_mul.mp h₂
    obtain ⟨_, ⟨z, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp h₃
    refine ⟨t :: x, (!t) :: z.reverse, by simp, ?_⟩
    simp
  · intro w hw
    change w ∈ ({[some t]} : Language (Option Bool)) * (interp true * ({[none]} * 1)) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, h, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp h
    exact ⟨t :: x, [], by simp, rfl⟩
  · intro w hw
    change w ∈ ({[none]} : Language (Option Bool)) * (interp true * ({[some t]} * 1)) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, h, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨_, ⟨z, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp h
    exact ⟨[], t :: z.reverse, by simp, by simp⟩

private abbrev generates := Yields markedReversalGrammar

private theorem raw_bits (x : List Bool) : generates [B] (x.map some) := by
  induction x with
  | nil => exact yields_of_rule (g := markedReversalGrammar) (r := ⟨true, []⟩) (by decide) .nil
  | cons t x ih =>
    have hr : ⟨true, [bit(t), B]⟩ ∈ markedReversalGrammar.rules := by cases t <;> decide
    exact yields_of_rule hr (.terminal _ ih)

private theorem complete (x y : List Bool) (hne : x ≠ y) : generates [S] (encode x y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (hne rfl).elim
    | cons b y =>
      have hr : ⟨false, [sep, B, bit(b)]⟩ ∈ markedReversalGrammar.rules := by cases b <;> decide
      simpa [encode] using yields_of_rule hr
        (.terminal none ((raw_bits y.reverse).append (.terminal (some b) .nil)))
  | cons a x ih =>
    cases y with
    | nil =>
      have hr : ⟨false, [bit(a), B, sep]⟩ ∈ markedReversalGrammar.rules := by cases a <;> decide
      exact yields_of_rule hr (.terminal _ ((raw_bits x).append (.terminal none .nil)))
    | cons b y =>
      rw [around]
      by_cases he : a = b
      · subst b
        have hr : ⟨false, [bit(a), S, bit(a)]⟩ ∈ markedReversalGrammar.rules := by
          cases a <;> decide
        exact yields_of_rule hr (.terminal _ ((ih y (fun h => hne (h ▸ rfl))).append
          (.terminal (some a) .nil)))
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        have hr : ⟨false, [bit(a), B, sep, B, bit(!a)]⟩ ∈ markedReversalGrammar.rules := by
          cases a <;> decide
        have inner := (raw_bits x).append (.terminal none ((raw_bits y.reverse).append
          (.terminal (some (!a)) .nil)))
        simpa [encode, List.append_assoc] using yields_of_rule hr (.terminal (some a) inner)

/-- **Exact marked-reversal language.** This grammar generates precisely the encoded words
$x\#y^R$ with $x\ne y$, including unequal field lengths.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for a grammar. Correctness of these particular productions, including unequal field
lengths, is proved here. -/
theorem markedReversalGrammar_language :
    markedReversalGrammar.language = markedReversalInequality := by
  apply le_antisymm (language_le_of_valuation sound)
  rintro _ ⟨x, y, hne, rfl⟩
  exact mem_language_iff_yields.mpr (complete x y hne)

private theorem encode_injective {x y u v : List Bool} (h : encode x y = encode u v) :
    x = u ∧ y = v := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil =>
      have he : y.reverse.map some = v.reverse.map some := (List.cons.inj h).2
      exact ⟨rfl, List.reverse_inj.mp (List.map_injective_iff.mpr (Option.some_injective Bool) he)⟩
    | cons t u => simp [encode] at h
  | cons a x ih =>
    cases u with
    | nil => simp [encode] at h
    | cons b u =>
      obtain ⟨hab, ht⟩ := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨congrArg (· :: x) (Option.some.inj hab), rfl⟩

/-- **Membership test on well-formed inputs.** With one marker between the encoding of $x$
and the encoding of the reversal of $y$, membership is equivalent to $x\ne y$.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the target language; the equivalence for two encoded fields and one marker is proved
here. -/
theorem mem_markedReversalInequality_iff (x y : List Bool) :
    x.map some ++ none :: y.reverse.map some ∈ markedReversalInequality ↔ x ≠ y := by
  constructor
  · rintro ⟨u, v, hne, he⟩
    obtain ⟨rfl, rfl⟩ := encode_injective (x := x) (y := y) (u := u) (v := v) he
    exact hne
  · exact fun h => ⟨x, y, h, rfl⟩

/-- **Exactly one marker in every generated word.** Any terminal word of the reversal-mismatch
grammar contains one occurrence of the separator `none`.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for a grammar for a language with a single marker. The invariant for words generated by
these productions is proved here. -/
theorem markedReversalGrammar_count_separator {w : List (Option Bool)}
    (hw : w ∈ markedReversalGrammar.language) : w.count none = 1 := by
  rw [markedReversalGrammar_language] at hw
  obtain ⟨x, y, -, rfl⟩ := hw
  have nodigit (z : List Bool) : (z.map some).count none = 0 :=
    List.count_eq_zero_of_not_mem (by simp)
  simp [List.count_append, nodigit]

/-- **Marked reversal inequality is not regular.** No deterministic finite automaton recognizes
this language of unequal binary fields with the second one written backwards.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 5, Exercise 1(r), p.
19, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for a grammar, not for a regularity classification. Nonregularity is proved here. -/
theorem markedReversalInequality_not_isRegular : ¬ markedReversalInequality.IsRegular := by
  let pre (n : ℕ) := (List.replicate n false).map some
  have inj : Function.Injective (markedReversalInequality.leftQuotient ∘ pre) := by
    intro m n hq
    change markedReversalInequality.leftQuotient (pre m) =
      markedReversalInequality.leftQuotient (pre n) at hq
    by_contra hne
    let x := List.replicate m false
    let y := List.replicate n false
    have hxy : x ≠ y := fun he => hne (by simpa [x, y] using congrArg List.length he)
    have hm := (mem_markedReversalInequality_iff x y).mpr hxy
    change none :: y.reverse.map some ∈ markedReversalInequality.leftQuotient (pre m) at hm
    rw [hq] at hm
    exact (mem_markedReversalInequality_iff y y).mp hm rfl
  intro hreg
  exact hreg.finite_range_leftQuotient.not_infinite
    ((Set.infinite_range_of_injective inj).mono (Set.range_comp_subset_range ..))

end Cslib.Language
