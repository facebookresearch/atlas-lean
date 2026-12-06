/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Soundness of recompression operations on word equations
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Relation
public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations

/-!
# Soundness of recompression operations on word equations

Wrapping a variable in words, replacing every occurrence of a word whose
occurrences do not overlap by a fresh letter, replacing a variable by a word,
and the pair and block compressions built from them never make an
unsatisfiable word equation satisfiable.

An ordinary word equation `U = V` over letters `Γ` and variables `𝓧` is
`WordEq`, with solutions taking values in `Γ*`; `Satisfies` says a substitution
solves it. Each operation below turns `U = V` into an equation `U' = V'` over
letters `Γ'` such that, if `U' = V'` has a solution with values in `Γ'*`, then
`U = V` has a solution with values in `Γ*` (`SoundReduction`): wrapping a
variable `X` by `wXv` (`wrapVariable`); replacing all occurrences of a nonempty
word `w` whose occurrences are pairwise disjoint
(`pairwiseDisjointOccurrences`) by a fresh letter (`compressWordEq`); replacing
a variable by a word (`replaceVariableByWord`); and block compression of a
letter (`compressBlocksEq`), replacing every maximal block `a^ℓ` of explicit
letters by a fresh letter depending only on `ℓ`. Fresh letters are new alphabet
summands (`Unit` for a single fresh letter, `ℕ` for one fresh letter per block
length), hence distinct from every old letter and, for blocks, distinct for
distinct lengths. Pair compression (`compressPairEq`) is word compression with
`w = [a, b]`; for `a ≠ b` its occurrences are automatically pairwise disjoint.
A single recompression step (`RecompStep`) is one of these operations applied
to a packaged equation (`EqPack`), possibly changing the alphabet; a finite run
(`RecompRun`) is any number of steps, so every nondeterministic procedure built
from these operations is sound, whatever its guesses. The executable scans
require decidable equality on letters and on variables.

Sources: Artur Jeż, "Recompression: a simple and powerful technique for word
equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3;
published in Journal of the ACM 63(1), Article 4 (2016),
https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20,
233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 3 and its proof
(Section 2, "Soundness and completeness"), and the soundness part of Lemma 4
for the procedures PairCompNCr and BlockCompNCr (Algorithm 2).
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.RecompressionSoundnessWanted

open Cslib.AutomatedReasoning.StringConstraints

/-- **Soundness of an equation transformation.** The transformation of an
equation over letters `α` into one over letters `β` is sound when
satisfiability of the new equation implies satisfiability of the original one:
the operation never turns an unsatisfiable equation into a satisfiable one. -/
public def SoundReduction {α β V : Type*} (original : WordEq α V)
    (reduced : WordEq β V) : Prop :=
  (∃ τ, reduced.Satisfies τ) → ∃ σ, original.Satisfies σ

/-- Replace every occurrence of the variable `X` in a pattern by `replacement`,
leaving explicit letters and other variables unchanged. -/
public def substVar {α V : Type*} [DecidableEq V] (X : V)
    (replacement : List (α ⊕ V)) (s : List (α ⊕ V)) : List (α ⊕ V) :=
  s.flatMap fun
    | .inl a => [.inl a]
    | .inr Y => if Y = X then replacement else [.inr Y]

/-- Replace every occurrence of the variable `X` on both sides of an equation
by the replacement pattern. -/
public def substVarEq {α V : Type*} [DecidableEq V] (e : WordEq α V) (X : V)
    (replacement : List (α ⊕ V)) : WordEq α V :=
  ⟨substVar X replacement e.lhs, substVar X replacement e.rhs⟩

/-- Wrap every occurrence of the variable `X` between the constant words `w`
and `v`: each `X` becomes `wXv`. The alphabet is unchanged. -/
public def wrapVariable {α V : Type*} [DecidableEq V] (e : WordEq α V) (X : V)
    (w v : List α) : WordEq α V :=
  substVarEq e X (w.map Sum.inl ++ (.inr X :: v.map Sum.inl))

/-- Replace every occurrence of the variable `X` by the constant word `w`,
possibly empty. The alphabet is unchanged. -/
public def replaceVariableByWord {α V : Type*} [DecidableEq V] (e : WordEq α V)
    (X : V) (w : List α) : WordEq α V :=
  substVarEq e X (w.map Sum.inl)

/-- An occurrence of the word `w` in a pattern at position `i`: the `|w|`
symbols starting at `i` are exactly the letters of `w`. Variables never match
letters. -/
public def wordOccursAt {α V : Type*} (w : List α) (s : List (α ⊕ V))
    (i : ℕ) : Prop :=
  (s.drop i).take w.length = w.map Sum.inl

/-- All occurrences of `w` in the pattern are pairwise disjoint: any two
distinct occurrence positions are at least `|w|` apart, so no two occurrences
overlap. -/
public def pairwiseDisjointOccurrences {α V : Type*} (w : List α)
    (s : List (α ⊕ V)) : Prop :=
  ∀ i j, wordOccursAt w s i → wordOccursAt w s j → i ≠ j →
    i + w.length ≤ j ∨ j + w.length ≤ i

/-- Remove a prefix of explicit letters from a pattern, if present; variables
never match letters. -/
public def stripWordPrefix {α V : Type*} [DecidableEq α] :
    List α → List (α ⊕ V) → Option (List (α ⊕ V))
  | [], s => some s
  | a :: u, .inl b :: s => if b = a then stripWordPrefix u s else none
  | _ :: _, _ => none

/-- Embed a pattern symbol in the alphabet extended by one fresh letter,
preserving variables. -/
public def liftWordSymbol {α V : Type*} : α ⊕ V → (α ⊕ Unit) ⊕ V :=
  Sum.map Sum.inl id

/-- Scan a pattern from left to right, replacing each match of `w` by the fresh
letter; the empty word is never compressed. Fuel `n` bounds the scan; the
operation below uses the input length. -/
public def compressWordAux {α V : Type*} [DecidableEq α] (w : List α) :
    ℕ → List (α ⊕ V) → List ((α ⊕ Unit) ⊕ V)
  | 0, s => s.map liftWordSymbol
  | _ + 1, [] => []
  | n + 1, hd :: tl =>
    if w = [] then liftWordSymbol hd :: compressWordAux w n tl
    else match stripWordPrefix w (hd :: tl) with
      | some rest => .inl (.inr ()) :: compressWordAux w n rest
      | none => liftWordSymbol hd :: compressWordAux w n tl

/-- Replace occurrences of the word `w` in a pattern by a single fresh letter,
selected from left to right without overlap. Under pairwise-disjoint
occurrences this replaces every occurrence. -/
public def compressWord {α V : Type*} [DecidableEq α] (w : List α)
    (s : List (α ⊕ V)) : List ((α ⊕ Unit) ⊕ V) :=
  compressWordAux w s.length s

/-- Replace occurrences of `w` on both sides of an equation by a fresh
letter. -/
public def compressWordEq {α V : Type*} [DecidableEq α] (e : WordEq α V)
    (w : List α) : WordEq (α ⊕ Unit) V :=
  ⟨compressWord w e.lhs, compressWord w e.rhs⟩

/-- Peel the maximal initial run of the explicit letter `a`, returning its
length and the remaining suffix. Variables end the run. -/
public def peelRun {α V : Type*} [DecidableEq α] (a : α) :
    List (α ⊕ V) → ℕ × List (α ⊕ V)
  | [] => (0, [])
  | .inr x :: s => (0, .inr x :: s)
  | .inl b :: s =>
    if b = a then
      let p := peelRun a s
      (p.1 + 1, p.2)
    else (0, .inl b :: s)

/-- Embed a pattern symbol in the alphabet extended by fresh block letters,
preserving variables. -/
public def liftBlockSymbol {α V : Type*} : α ⊕ V → (α ⊕ ℕ) ⊕ V :=
  Sum.map Sum.inl id

/-- Scan a pattern from left to right, replacing every maximal block of the
explicit letter `a` by the fresh letter of its length. Fuel `n` bounds the
scan; the operation below uses the input length. -/
public def compressBlocksAux {α V : Type*} [DecidableEq α] (a : α) :
    ℕ → List (α ⊕ V) → List ((α ⊕ ℕ) ⊕ V)
  | 0, s => s.map liftBlockSymbol
  | _ + 1, [] => []
  | n + 1, hd :: tl =>
    match peelRun a (hd :: tl) with
    | (0, _) => liftBlockSymbol hd :: compressBlocksAux a n tl
    | (k + 1, rest) => .inl (.inr (k + 1)) :: compressBlocksAux a n rest

/-- Replace every maximal block of the explicit letter `a` in a pattern by the
fresh letter of its length, distinct letters for distinct lengths. -/
public def compressBlocks {α V : Type*} [DecidableEq α] (a : α)
    (s : List (α ⊕ V)) : List ((α ⊕ ℕ) ⊕ V) :=
  compressBlocksAux a s.length s

/-- Block compression of the letter `a` on both sides of an equation. -/
public def compressBlocksEq {α V : Type*} [DecidableEq α] (e : WordEq α V)
    (a : α) : WordEq (α ⊕ ℕ) V :=
  ⟨compressBlocks a e.lhs, compressBlocks a e.rhs⟩

/-- Pair compression of the letters `a` and `b`: word compression with
`w = [a, b]`. -/
public def compressPair {α V : Type*} [DecidableEq α] (a b : α)
    (s : List (α ⊕ V)) : List ((α ⊕ Unit) ⊕ V) :=
  compressWord [a, b] s

/-- Pair compression of `a` and `b` on both sides of an equation. -/
public def compressPairEq {α V : Type*} [DecidableEq α] (e : WordEq α V)
    (a b : α) : WordEq (α ⊕ Unit) V :=
  compressWordEq e [a, b]

/-- A word equation packaged with its alphabet type, so that runs can change
the alphabet at each step while keeping the variables fixed. -/
public def EqPack (V : Type v) := Σ α : Type u, WordEq α V

/-- A single recompression step between packaged equations: wrapping a variable,
word compression, replacing a variable by a word, block compression, or pair
compression. Each constructor carries the side conditions of the corresponding
soundness clause. -/
public inductive RecompStep (V : Type v) : EqPack V → EqPack V → Prop where
  | wrap {α : Type u} [DecidableEq V] (e : WordEq α V) (X : V) (w v : List α) :
      RecompStep V ⟨α, e⟩ ⟨α, wrapVariable e X w v⟩
  | compressWord {α : Type u} [DecidableEq α] (e : WordEq α V) (w : List α)
      (hne : w ≠ []) (hl : pairwiseDisjointOccurrences w e.lhs)
      (hr : pairwiseDisjointOccurrences w e.rhs) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ Unit, compressWordEq e w⟩
  | replaceVar {α : Type u} [DecidableEq V] (e : WordEq α V) (X : V)
      (w : List α) :
      RecompStep V ⟨α, e⟩ ⟨α, replaceVariableByWord e X w⟩
  | compressBlocks {α : Type u} [DecidableEq α] (e : WordEq α V) (a : α) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ ℕ, compressBlocksEq e a⟩
  | compressPair {α : Type u} [DecidableEq α] (e : WordEq α V) (a b : α)
      (h : a ≠ b) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ Unit, compressPairEq e a b⟩

/-- A finite run of recompression steps: the reflexive-transitive closure of
single steps, so runs may be empty and may change the alphabet at each step. -/
public def RecompRun (V : Type v) (p q : EqPack V) : Prop :=
  Relation.ReflTransGen (RecompStep V) p q

/-- **Soundness of recompression operations.** Let `U = V` be a word equation
over letters `Γ` and variables `𝓧`, with solutions taking values in `Γ*`. Each
of the following operations produces an equation `U' = V'` over letters `Γ'`
such that, if `U' = V'` has a solution with values in `Γ'*`, then `U = V` has a
solution with values in `Γ*`: wrapping every occurrence of a variable `X` by
`wXv`; replacing all occurrences of a nonempty word `w` whose occurrences are
pairwise disjoint by a fresh letter; replacing every occurrence of a variable
`X` by a word; block compression of a letter, replacing every maximal block
`a^ℓ` of explicit letters by a fresh letter depending only on `ℓ`; and pair
compression of distinct letters, the case `w = ab` of word compression, whose
occurrences are automatically pairwise disjoint. Every finite run of these
operations is sound, so every nondeterministic procedure built from them is
sound, whatever its guesses.
Source: Artur Jeż, "Recompression: a simple and powerful technique for word
equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3;
published in Journal of the ACM 63(1), Article 4 (2016),
https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20,
233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 3 and its proof
(Section 2, "Soundness and completeness"), and the soundness part of Lemma 4
for the procedures PairCompNCr and BlockCompNCr (Algorithm 2). -/
public theorem_wanted recompression_sound {α : Type u} {V : Type v} [DecidableEq α]
    [DecidableEq V] (e : WordEq α V) :
    (∀ (X : V) (w v : List α), SoundReduction e (wrapVariable e X w v)) ∧
      (∀ (w : List α), w ≠ [] →
        pairwiseDisjointOccurrences w e.lhs → pairwiseDisjointOccurrences w e.rhs →
        SoundReduction e (compressWordEq e w)) ∧
      (∀ (X : V) (w : List α), SoundReduction e (replaceVariableByWord e X w)) ∧
      (∀ (a : α), SoundReduction e (compressBlocksEq e a)) ∧
      (∀ (a b : α), a ≠ b →
        pairwiseDisjointOccurrences [a, b] e.lhs ∧
          pairwiseDisjointOccurrences [a, b] e.rhs ∧
          SoundReduction e (compressPairEq e a b)) ∧
      ∀ {β : Type u} (f : WordEq β V),
        RecompRun V ⟨α, e⟩ ⟨β, f⟩ → SoundReduction e f

end Cslib.RecompressionSoundnessWanted
