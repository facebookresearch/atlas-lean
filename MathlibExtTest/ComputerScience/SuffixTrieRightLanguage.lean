/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.SuffixTrieRightLanguage

/-!
# Tests for right-language equivalence in a suffix trie

On the input `[0, 1, 0]`, whose suffixes overlap, the states labelled `[0, 1]` and
`[1]` share the right language `{[0]}` and are joined by an essential-free suffix-link
path, in either direction of the disjunction; every state is equivalent to itself by
the length-zero subpath. The states labelled `[0]` and `[1, 0]` have distinct right
languages, so no essential-free path joins them in either direction. Each right
language is the left quotient by the state's label, the right languages are exactly
the nonempty left quotients, and the empty language is not a right language.

Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §5, Theorem 3, https://doi.org/10.1007/BF01206331.
-/

namespace MathlibExtTest.ComputerScience.SuffixTrieRightLanguage

open Cslib.Algorithms.Lean.SuffixTrie

/-- Test input with overlapping suffixes. -/
private def T : List ℕ := [0, 1, 0]

/-- The state labelled `[0, 1]`. -/
private def s01 : State T := ⟨[0, 1], ⟨[], [0], rfl⟩⟩

/-- The state labelled `[1]`. -/
private def s1 : State T := ⟨[1], ⟨[0], [0], rfl⟩⟩

/-- The state labelled `[1, 0]`. -/
private def s10 : State T := ⟨[1, 0], ⟨[0], [], rfl⟩⟩

/-- The state labelled `[0]`. -/
private def s0 : State T := ⟨[0], ⟨[], [1, 0], rfl⟩⟩

/-- Acceptance means being a suffix, for the test input. -/
private theorem specAccepts (w : List ℕ) : w ∈ (automaton T).accepts ↔ w <:+ T :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.1 w

/-- Every right language of the test input is the left quotient by the state's label. -/
private theorem quot_mem (u : State T) :
    rightLanguage T u = (automaton T).accepts.leftQuotient u.val :=
  (suffixTrie_rightLanguageEquiv T u u).2.1 u

/-- A length-two infix ending in `1` in the test input starts with `0`. -/
private theorem infix_succ (c : ℕ) (h : [c, 1] <:+: T) : c = 0 := by
  obtain ⟨a, b, hab⟩ := h
  have hlen : a.length + b.length = 1 := by
    have h := congrArg List.length hab
    simp [T] at h
    omega
  cases ea : a with
  | nil =>
    rw [ea] at hab
    simp [T] at hab
    exact hab.1
  | cons x tl =>
    cases etl : tl with
    | nil =>
      rw [ea, etl] at hab
      simp [T] at hab
    | cons y rest =>
      rw [ea, etl] at hlen
      simp only [List.length_cons] at hlen
      omega

/-- Every suffix-link source of `[1]` is the state labelled `[0, 1]`. -/
private theorem source_into_s1 (p : State T) (h : SuffixLink T p s1) : p = s01 := by
  obtain ⟨c, hc⟩ := h
  have hmem : p.val <:+: T := p.property
  rw [hc] at hmem
  have hc0 : c = 0 := infix_succ c hmem
  apply Subtype.ext
  show p.val = [0, 1]
  rw [hc, hc0]
  rfl

/-- The state labelled `[1]` is not essential. -/
private theorem notEssential_s1 : ¬ IsEssential T s1 := by
  rintro (hpre | ⟨p, q, hne, hp, hq⟩)
  · exact absurd hpre (by decide)
  · have hp' := source_into_s1 p hp
    have hq' := source_into_s1 q hq
    exact hne (hp'.trans hq'.symm)

/-- The suffix link from `[0, 1]` to `[1]` deletes the head symbol. -/
private theorem slink01 : SuffixLink T s01 s1 := ⟨0, rfl⟩

/-- The essential-free suffix-link path from `[0, 1]` to `[1]`. -/
private theorem path01 : Relation.ReflTransGen
    (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) s01 s1 :=
  Relation.ReflTransGen.head ⟨slink01, notEssential_s1⟩ Relation.ReflTransGen.refl

/-- The equivalent pair shares its right language, forward direction. -/
private theorem equiv_forward : rightLanguage T s01 = rightLanguage T s1 :=
  (suffixTrie_rightLanguageEquiv T s01 s1).1.mpr (Or.inl path01)

/-- The equivalent pair shares its right language, backward direction. -/
private theorem equiv_backward : rightLanguage T s1 = rightLanguage T s01 :=
  (suffixTrie_rightLanguageEquiv T s1 s01).1.mpr (Or.inr path01)

/-- A state is equivalent to itself by the length-zero subpath. -/
private theorem equiv_self : rightLanguage T s0 = rightLanguage T s0 :=
  (suffixTrie_rightLanguageEquiv T s0 s0).1.mpr
    (Or.inl Relation.ReflTransGen.refl)

/-- `[1, 0]` continues `[0]` to the whole input, so it is accepted from `[0]`. -/
private theorem mem_s0 : [1, 0] ∈ rightLanguage T s0 := by
  rw [quot_mem, Language.mem_leftQuotient, specAccepts]
  exact List.suffix_rfl

/-- `[1, 0]` does not continue `[1, 0]` to a suffix, so it is rejected from `[1, 0]`. -/
private theorem notMem_s10 : [1, 0] ∉ rightLanguage T s10 := by
  rw [quot_mem, Language.mem_leftQuotient, specAccepts]
  decide

/-- The states `[0]` and `[1, 0]` have distinct right languages. -/
private theorem not_equiv : rightLanguage T s0 ≠ rightLanguage T s10 :=
  fun h => notMem_s10 (h ▸ mem_s0)

/-- No essential-free suffix-link path joins `[0]` and `[1, 0]` in either direction. -/
private theorem no_path :
    ¬ (Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
      s0 s10 ∨
      Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
      s10 s0) :=
  fun h => not_equiv ((suffixTrie_rightLanguageEquiv T s0 s10).1.mpr h)

/-- The right language of `[1]` is the left quotient by `[1]`. -/
private theorem quot_s1 : rightLanguage T s1 = (automaton T).accepts.leftQuotient [1] :=
  quot_mem s1

/-- `[0]` is accepted from both `[0, 1]` and `[1]`. -/
private theorem mem_pair : [0] ∈ rightLanguage T s01 ∧ [0] ∈ rightLanguage T s1 := by
  constructor
  · rw [quot_mem, Language.mem_leftQuotient, specAccepts]
    exact List.suffix_rfl
  · rw [quot_mem, Language.mem_leftQuotient, specAccepts]
    exact ⟨[0], rfl⟩

/-- The right language of `[0, 1]` is exactly `{[0]}`, shown directly. -/
private theorem rightLanguage_s01 : rightLanguage T s01 = {[0]} := by
  ext w
  have hL : w ∈ rightLanguage T s01 ↔ [0, 1] ++ w <:+ [0, 1, 0] := by
    rw [quot_mem, Language.mem_leftQuotient, specAccepts]
    rfl
  rw [hL]
  constructor
  · intro h
    obtain ⟨pre, hpre⟩ := h
    have hlen : pre.length + w.length = 1 := by
      have h := congrArg List.length hpre
      simp at h
      omega
    have hw : w = [0] := by
      cases w with
      | nil =>
        cases pre with
        | nil => simp at hpre
        | cons y ys =>
          cases ys with
          | nil => simp at hpre
          | cons z zs => simp at hlen
      | cons x ws =>
        cases ws with
        | nil =>
          cases pre with
          | nil =>
            simp at hpre
            simp [hpre]
          | cons y ys => simp at hlen
        | cons y ys => simp at hlen; omega
    rw [hw]
    exact Set.mem_singleton [0]
  · intro h
    have hw : w = [0] := Set.mem_singleton_iff.mp h
    rw [hw]
    exact List.suffix_rfl

/-- The right language of `[1]` is exactly `{[0]}`, shown directly. -/
private theorem rightLanguage_s1 : rightLanguage T s1 = {[0]} := by
  ext w
  have hL : w ∈ rightLanguage T s1 ↔ [1] ++ w <:+ [0, 1, 0] := by
    rw [quot_mem, Language.mem_leftQuotient, specAccepts]
    rfl
  rw [hL]
  constructor
  · intro h
    obtain ⟨pre, hpre⟩ := h
    have hlen : pre.length + w.length = 2 := by
      have h := congrArg List.length hpre
      simp at h
      omega
    have hw : w = [0] := by
      cases w with
      | nil =>
        cases pre with
        | nil => simp at hlen
        | cons y1 ys1 =>
          cases ys1 with
          | nil => simp at hlen
          | cons y2 ys2 =>
            cases ys2 with
            | nil => simp at hpre
            | cons y3 ys3 => simp at hlen
      | cons x1 ws1 =>
        cases ws1 with
        | nil =>
          cases pre with
          | nil => simp at hlen
          | cons y ys =>
            cases ys with
            | nil =>
              simp at hpre
              simp [hpre.2]
            | cons z zs => simp at hlen
        | cons x2 ws2 =>
          cases ws2 with
          | nil =>
            cases pre with
            | nil => simp at hpre
            | cons y ys => simp at hlen
          | cons x3 ws3 => simp at hlen; omega
    rw [hw]
    exact Set.mem_singleton [0]
  · intro h
    have hw : w = [0] := Set.mem_singleton_iff.mp h
    rw [hw]
    exact ⟨[0], rfl⟩

/-- The equivalent pair shares its right language, shown directly. -/
private theorem equiv_direct : rightLanguage T s01 = rightLanguage T s1 := by
  rw [rightLanguage_s01, rightLanguage_s1]

/-- Equal right languages give an essential-free suffix-link path. -/
private theorem path_of_equiv :
    Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
      s01 s1 ∨
      Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
      s1 s01 :=
  (suffixTrie_rightLanguageEquiv T s01 s1).1.mp equiv_direct

/-- The right language of `[1]` is a nonempty left quotient. -/
private theorem range_mem :
    rightLanguage T s1 ∈
      {q | q ∈ Set.range (automaton T).accepts.leftQuotient ∧ q ≠ 0} := by
  have h3 := (suffixTrie_rightLanguageEquiv T s1 s1).2.2
  rw [← h3]
  exact Set.mem_range_self s1

/-- The empty language is not a right language. -/
private theorem zero_not_mem : (0 : Language ℕ) ∉ Set.range (rightLanguage T) := by
  have h3 := (suffixTrie_rightLanguageEquiv T s0 s0).2.2
  rw [h3]
  exact fun h => h.2 rfl

end MathlibExtTest.ComputerScience.SuffixTrieRightLanguage
