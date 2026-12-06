/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RepeatedLetterOrder
public import CSLibExt.Computability.Automata.Register.OrderedAtoms

/-!
# The Myhill–Nerode classes of Example 2 and two-register necessity over `(ℚ, ≤)`

This module formalizes two remarks of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) about the language
of Example 2, `lastRepeated` (the words whose last atom occurs at an earlier position).

**Section 5, after Theorem 3.** The paper states that two words are Myhill–Nerode equivalent with
respect to Example 2 if and only if they contain the same set of letters. Read literally this is
false, because the empty continuation also compares membership: `a a` lies in the language and `a`
does not, yet both contain only the letter `a` (`not_nerodeRel_iff_sameAtoms`). The exact statement
(`nerodeRel_lastRepeated_iff`) is: two words are equivalent iff they contain the same set of atoms
and either both or neither lie in the language. The paper's use of the remark survives: the number
of distinct atoms is invariant under equivalence and under automorphisms, so the Myhill–Nerode
quotient is not orbit-finite over any infinite atom type and any relational structure
(`not_orbitFinite_nerodeClass_lastRepeated`). With Theorem 3 this shows again that Example 2 is not
deterministically recognizable over oligomorphic atoms
(`not_isDRARecognizable_lastRepeated_of_oligomorphic`), covering equality atoms and `(ℚ, ≤)`.

**Section 4, after Theorem 1.** Over `(ℚ, ≤)` the complement of Example 2 is recognized by a
nondeterministic automaton with two registers (Example 4), and "the use of two registers is
necessary": it is not recognized by any one-register nondeterministic automaton
(`not_isOneNRARecognizable_compl_lastRepeated_rat`). Otherwise Example 2 and its complement would
both be one-register recognizable, so Theorem 2 (the Myhill–Nerode collapse, applicable since
`(ℚ, ≤)` admits WQO) would make the Myhill–Nerode quotient of Example 2 orbit-finite.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 4 (after Theorem 1) and Section 5
  (after Theorem 3).
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language

/-! ### Equivariance -/

section Equivariance

variable {G S Atom : Type*} [Group G] [MulAction G Atom]

theorem map_snd_actWord (g : G) (w : List (S × Atom)) :
    (actWord g w).map Prod.snd = (w.map Prod.snd).map (g • ·) := by
  simp [actWord, actLetter]

/-- Example 2 is invariant under every group acting on the atoms. -/
theorem isEquivariantLang_lastRepeated :
    IsEquivariantLang G (lastRepeated : Language (S × Atom)) := by
  rw [isEquivariantLang_iff]
  intro g w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w q =>
    rw [actWord_append, actWord_cons, actWord_nil, append_singleton_mem_lastRepeated,
      append_singleton_mem_lastRepeated, map_snd_actWord]
    exact List.mem_map_of_injective (MulAction.injective g)

end Equivariance

/-! ### Section 5: the exact Myhill–Nerode equivalence of Example 2 -/

section Nerode

variable {S Atom : Type*}

/-- Appending a nonempty continuation `z ++ [q]`: the result lies in Example 2 iff the last atom
`q` occurs in `u` or in `z`. -/
theorem append_append_singleton_mem_lastRepeated {u z : List (S × Atom)} {q : S × Atom} :
    u ++ (z ++ [q]) ∈ (lastRepeated : Language (S × Atom)) ↔
      q.2 ∈ u.map Prod.snd ∨ q.2 ∈ z.map Prod.snd := by
  rw [← List.append_assoc, append_singleton_mem_lastRepeated, List.map_append, List.mem_append]

/-- **Section 5, exact form**: two words are Myhill–Nerode equivalent with respect to Example 2 iff
they contain the same atoms and agree on membership in Example 2. -/
theorem nerodeRel_lastRepeated_iff {u v : List (S × Atom)} :
    nerodeRel (lastRepeated : Language (S × Atom)) u v ↔
      (∀ a, a ∈ u.map Prod.snd ↔ a ∈ v.map Prod.snd) ∧
        (u ∈ (lastRepeated : Language (S × Atom)) ↔ v ∈ (lastRepeated : Language (S × Atom))) := by
  rw [nerodeRel_iff]
  constructor
  · intro h
    have hone : ∀ {u v : List (S × Atom)},
        (∀ z, u ++ z ∈ (lastRepeated : Language (S × Atom)) ↔ v ++ z ∈ lastRepeated) →
          ∀ a, a ∈ u.map Prod.snd → a ∈ v.map Prod.snd := by
      intro u v h a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have hu : u ++ [p] ∈ (lastRepeated : Language (S × Atom)) :=
        append_singleton_mem_lastRepeated.mpr ha
      exact append_singleton_mem_lastRepeated.mp ((h [p]).mp hu)
    refine ⟨fun a => ⟨hone h a, hone (fun z => (h z).symm) a⟩, ?_⟩
    simpa using h []
  · rintro ⟨hatoms, hmem⟩ z
    induction z using List.reverseRecOn with
    | nil => simpa using hmem
    | append_singleton z q =>
      rw [append_append_singleton_mem_lastRepeated, append_append_singleton_mem_lastRepeated,
        hatoms]

/-- **Section 5, the printed phrase is false**: "two words are Myhill–Nerode equivalent iff they
contain the same set of letters" fails for `a a` and `a`, which contain the same letters but differ
on the empty continuation. -/
theorem not_nerodeRel_iff_sameAtoms (s : S) (a : Atom) :
    ¬∀ u v : List (S × Atom), nerodeRel (lastRepeated : Language (S × Atom)) u v ↔
      ∀ b, b ∈ u.map Prod.snd ↔ b ∈ v.map Prod.snd := by
  intro h
  have hrel := (h [(s, a), (s, a)] [(s, a)]).mpr (by simp)
  have hmem := (nerodeRel_lastRepeated_iff.mp hrel).2
  have h₁ : [(s, a), (s, a)] ∈ (lastRepeated : Language (S × Atom)) := by
    rw [show [(s, a), (s, a)] = [(s, a)] ++ [(s, a)] from rfl, append_singleton_mem_lastRepeated]
    simp
  have h₂ : [(s, a)] ∉ (lastRepeated : Language (S × Atom)) := by
    rw [show [(s, a)] = ([] : List (S × Atom)) ++ [(s, a)] from rfl,
      append_singleton_mem_lastRepeated]
    simp
  exact h₂ (hmem.mp h₁)

/-- The number of distinct atoms of a word. -/
noncomputable def atomCount (w : List (S × Atom)) : ℕ :=
  open scoped Classical in (w.map Prod.snd).toFinset.card

theorem atomCount_eq_of_nerodeRel {u v : List (S × Atom)}
    (h : nerodeRel (lastRepeated : Language (S × Atom)) u v) : atomCount u = atomCount v := by
  classical
  have hatoms := (nerodeRel_lastRepeated_iff.mp h).1
  have hset : (u.map Prod.snd).toFinset = (v.map Prod.snd).toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact hatoms a
  unfold atomCount
  convert congrArg Finset.card hset

theorem atomCount_actWord {G : Type*} [Group G] [MulAction G Atom] (g : G) (w : List (S × Atom)) :
    atomCount (actWord g w) = atomCount w := by
  classical
  unfold atomCount
  convert (Finset.card_image_of_injective (w.map Prod.snd).toFinset (MulAction.injective g))
    using 2
  rw [map_snd_actWord]
  ext a
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]

/-- **Section 5**: over any relational structure on an infinite atom type, the Myhill–Nerode
quotient of Example 2 is not orbit-finite: equivalent words and automorphic words have the same
number of distinct atoms, and every number occurs. -/
theorem not_orbitFinite_nerodeClass_lastRepeated {Sig : ℕ → Type*} {M : RelStructure Sig Atom}
    [Infinite Atom] [Nonempty S]
    (hL : IsEquivariantLang (RelAut M) (lastRepeated : Language (S × Atom))) :
    ¬OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass lastRepeated hL)) := by
  classical
  rintro ⟨F, -, reps, hfin, -, hcov⟩
  let rep : DataNerodeClass (lastRepeated : Language (S × Atom)) hL → List (S × Atom) :=
    fun x => x.toNerode.out
  have hrep : ∀ x, DataNerodeClass.mkClass (hL := hL) (rep x) = x := fun x =>
    DataNerodeClass.ext (Quotient.out_eq x.toNerode)
  obtain ⟨N, hN⟩ := (hfin.image fun y => atomCount (rep y)).bddAbove
  let s₀ := Classical.arbitrary S
  let f := Infinite.natEmbedding Atom
  let w : List (S × Atom) := (List.range (N + 1)).map fun i => (s₀, f i)
  have hw : atomCount w = N + 1 := by
    unfold atomCount
    have hmap : w.map Prod.snd = (List.range (N + 1)).map f := by simp [w]
    rw [hmap]
    convert List.toFinset_card_of_nodup (List.nodup_range.map f.injective)
    simp
  obtain ⟨y, hy, hxy⟩ := hcov (DataNerodeClass.mkClass (hL := hL) w) (Set.mem_univ _)
  obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp hxy
  let g : RelAut M := m
  have hg : g • y = DataNerodeClass.mkClass w := hm
  rw [← hrep y, DataNerodeClass.smul_mkClass, DataNerodeClass.mkClass_eq_iff] at hg
  have hcount : atomCount (rep y) = N + 1 := by
    rw [← atomCount_actWord g, atomCount_eq_of_nerodeRel hg, hw]
  have hle : atomCount (rep y) ≤ N := hN ⟨y, hy, rfl⟩
  omega

/-- **Section 5**: by Theorem 3 (the direction proved for every oligomorphic structure), Example 2
is not deterministically recognizable over any oligomorphic relational structure on an infinite
atom type, in particular over equality atoms and over `(ℚ, ≤)`. -/
theorem not_isDRARecognizable_lastRepeated_of_oligomorphic {Sig : ℕ → Type*}
    {M : RelStructure Sig Atom} [Infinite Atom] [Nonempty S] (holigo : Oligomorphic M) :
    ¬IsDRARecognizable M (lastRepeated : Language (S × Atom)) := fun h => by
  obtain ⟨hL, hOF⟩ := orbitFinite_nerodeClass_of_dra holigo h
  exact not_orbitFinite_nerodeClass_lastRepeated hL hOF

end Nerode

/-! ### Section 4: two registers are necessary over `(ℚ, ≤)` -/

section TwoRegisters

variable {S : Type*} [Finite S] [Nonempty S]

/-- **Section 4**: over `(ℚ, ≤)`, the complement of Example 2 is not recognized by any one-register
nondeterministic automaton. Otherwise Example 2 and its complement would both be one-register
recognizable, and Theorem 2 (the Myhill–Nerode collapse for atoms admitting WQO) would make the
Myhill–Nerode quotient of Example 2 orbit-finite. -/
theorem not_isOneNRARecognizable_compl_lastRepeated_rat :
    ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ))ᶜ := fun h => by
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  obtain ⟨hL, hOF⟩ := oneNra_and_coOneNra_imp_orbitFinite_nerodeClass admitsWQO_orderStructure
    isOneNRARecognizable_lastRepeated h
  exact not_orbitFinite_nerodeClass_lastRepeated hL hOF

/-- **Section 4 and Example 4**: over `(ℚ, ≤)`, the complement of Example 2 is recognized by a
nondeterministic automaton with two registers (and finitely many states), but by none with one
register. -/
theorem compl_lastRepeated_rat_two_registers :
    (∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton (orderStructure ℚ) S Q 2),
      A.language = (lastRepeated : Language (S × ℚ))ᶜ) ∧
      ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (S × ℚ))ᶜ :=
  ⟨⟨Bool × Bool × Bool, inferInstance, lastFreshOrderNRA S, lastFreshOrderNRA_language⟩,
    not_isOneNRARecognizable_compl_lastRepeated_rat⟩

end TwoRegisters

end Cslib.Automata.Register
