/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.EffectiveSynthesisDecide
public import CSLibExt.Computability.Automata.Register.Determinization
public import Mathlib.Data.FinEnum

/-!
# Effective synthesis of a DRA from two complementary NRA

Section 9 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) remarks that the proof of Theorem 1 is
effective: given two NRA with complementary languages, an equivalent DRA can be computed. This
module gives such an algorithm over the atoms `ℕ`, as a search over an enumeration of all finite
DRA descriptions with an exact test:

* `candidates S m` lists finite descriptions of register automata with at most `m` states (one of
  them initial), at most `m` registers and at most `m` rules with guards of depth at most `m`;
  every DRA with finitely many states is, up to renaming its states, among them
  (`exists_mem_candidates`).
* `test A B D` decides that `D` is deterministic, `L(A) ⊆ L(D)` (emptiness of `A ∩ Dᶜ`), and
  `L(B) ∩ L(D) = ∅`, using the deciders of `EffectiveSynthesisDecide`. When `L(B) = L(A)ᶜ`, a
  passing candidate recognizes exactly `L(A)`.
* `synthesize A B h` returns the first passing candidate. It terminates because Theorem 1
  (`nra_and_coNra_imp_dra`) guarantees that some DRA recognizes `L(A)`, and the test accepts
  every such DRA (`test_eq_true_of`).

Without complementarity, a passing candidate is still a deterministic separator of `L(A)` from
`L(B)`; the search is then a semi-decision procedure for the existence of a DRA separator
(`searchUpTo_isSome_of_separator`, `test_eq_true_iff_separates`). The paper states that this
separability problem is decidable for a fixed number of registers and open in general; nothing
here decides it.

## Correspondence with the paper's automata

An input `RADesc S Q r` is a register automaton without guessing in the sense of Section 2 over
equality atoms: finitely many control states `Q`, a finite label alphabet `S`, `r` registers,
a list of initial and of accepting states, and a finite list of rules `(p, s, φ, st, q)` with a
quantifier-free equality guard `φ` over the registers and the input atom, an optional register
`st` storing the input atom, and a target state `q`. `RADesc.toRA` turns it into the
`RegisterAutomaton (eqStructure ℕ) S Q r` of `CSLibExt.Computability.Automata.Register.Basic`,
whose `language` is the paper's `L(A)` over the atoms `ℕ`; data words are lists of labeled atoms
`S × ℕ`. The kit's `IsNRARecognizable` asks for at least one register, so `synthesize` asks for
`0 < r` and `0 < r'`. The output is a `Candidate`, a description with states `Fin n` and `r`
registers; `synthesize_isDeterministic` and `synthesize_r_pos` state that it is a DRA in the
sense of Section 2 (`RegisterAutomaton.IsDeterministic`, with at least one register).

`EffectiveSynthesisBounds` adds the register and control budgets of Section 9 as a filter
(`synthesizeBounded`), which bounds the size of the returned machine. Neither search has a
proved running-time bound, and only very small witnesses are found in practice (see the tests).

## Main definitions

* `Cslib.Automata.Register.EffectiveSynthesis.Candidate`: a finite description with its numbers
  of states and registers.
* `allGuards`, `allRules`, `listsUpTo`, `candidates`: the enumeration.
* `test`: the exact test of a candidate.
* `searchUpTo`: bounded search; `synthesize`: the terminating search under complementarity.

## Main results

* `test_eq_true_iff_separates`: `test A B D = true` iff `D` is deterministic, `L(A) ⊆ L(D)` and
  `L(B)` is disjoint from `L(D)`.
* `exists_test_eq_true`: under complementarity some candidate passes the test.
* `synthesize_isDeterministic`, `synthesize_language`: the synthesized automaton is a DRA
  recognizing `L(A)`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 1 and Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.EffectiveSynthesis

/-! ### Enumerating guards -/

section Guards

variable {r : ℕ}

/-- The variables of guards: the input atom (`none`) and the registers. -/
def allVars (r : ℕ) : List (Option (Fin r)) :=
  none :: (List.finRange r).map some

theorem mem_allVars (u : Option (Fin r)) : u ∈ allVars r := by
  cases u with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- The nesting depth of a guard. -/
def guardDepth : Register.QFFormula eqSig r → ℕ
  | .top | .bot | .eq _ _ | .rel _ _ => 0
  | .neg φ => guardDepth φ + 1
  | .and φ ψ | .or φ ψ => max (guardDepth φ) (guardDepth ψ) + 1

/-- All equality guards over `r` registers of depth at most `m`. -/
def allGuards (r : ℕ) : ℕ → List (Register.QFFormula eqSig r)
  | 0 => .top :: .bot :: (allVars r).flatMap fun u => (allVars r).map fun v => .eq u v
  | m + 1 =>
    allGuards r m ++ (allGuards r m).map .neg ++
      (allGuards r m).flatMap (fun φ => (allGuards r m).map (.and φ)) ++
      (allGuards r m).flatMap (fun φ => (allGuards r m).map (.or φ))

theorem allGuards_subset_succ (m : ℕ) : allGuards r m ⊆ allGuards r (m + 1) := by
  intro φ hφ
  simp only [allGuards, List.mem_append]
  exact Or.inl (Or.inl (Or.inl hφ))

theorem allGuards_mono {m m' : ℕ} (h : m ≤ m') : allGuards r m ⊆ allGuards r m' := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (allGuards_subset_succ _)

theorem mem_allGuards_guardDepth (φ : Register.QFFormula eqSig r) :
    φ ∈ allGuards r (guardDepth φ) := by
  induction φ with
  | top => exact List.mem_cons_self
  | bot => exact List.mem_cons_of_mem _ List.mem_cons_self
  | eq u v =>
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_flatMap.mpr ⟨u, mem_allVars u, List.mem_map.mpr ⟨v, mem_allVars v, rfl⟩⟩
  | rel R _ => exact PEmpty.elim R
  | neg φ ih =>
    simp only [guardDepth, allGuards, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨φ, ih, rfl⟩)))
  | and φ ψ ih₁ ih₂ =>
    simp only [guardDepth, allGuards, List.mem_append]
    refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨φ, allGuards_mono (le_max_left _ _) ih₁,
      List.mem_map.mpr ⟨ψ, allGuards_mono (le_max_right _ _) ih₂, rfl⟩⟩))
  | or φ ψ ih₁ ih₂ =>
    simp only [guardDepth, allGuards, List.mem_append]
    refine Or.inr (List.mem_flatMap.mpr ⟨φ, allGuards_mono (le_max_left _ _) ih₁,
      List.mem_map.mpr ⟨ψ, allGuards_mono (le_max_right _ _) ih₂, rfl⟩⟩)

theorem mem_allGuards {φ : Register.QFFormula eqSig r} {m : ℕ} (h : guardDepth φ ≤ m) :
    φ ∈ allGuards r m :=
  allGuards_mono h (mem_allGuards_guardDepth φ)

end Guards

/-! ### Enumerating automata -/

variable {S : Type*} [FinEnum S]

/-- All transition rules with states `Fin n`, `r` registers and guards of depth at most `m`. -/
def allRules (S : Type*) [FinEnum S] (n r m : ℕ) : List (TransitionRule (Fin n) S eqSig r) :=
  (List.finRange n).flatMap fun p => (FinEnum.toList S).flatMap fun s =>
    (allGuards r m).flatMap fun φ => (allVars r).flatMap fun st =>
      (List.finRange n).map fun q => ⟨p, s, φ, st, q⟩

theorem mem_allRules {n r m : ℕ} (t : TransitionRule (Fin n) S eqSig r)
    (ht : guardDepth t.guard ≤ m) : t ∈ allRules S n r m := by
  obtain ⟨p, s, φ, st, q⟩ := t
  simp only [allRules, List.mem_flatMap, List.mem_map]
  exact ⟨p, List.mem_finRange p, s, FinEnum.mem_toList s, φ, mem_allGuards ht, st,
    mem_allVars st, q, List.mem_finRange q, rfl⟩

/-- All lists of length at most `k` with entries in `l`. -/
def listsUpTo {α : Type*} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: l.flatMap fun x => (listsUpTo l k).map (x :: ·)

theorem mem_listsUpTo {α : Type*} {l : List α} {xs : List α} {k : ℕ} (hk : xs.length ≤ k)
    (hxs : ∀ x ∈ xs, x ∈ l) : xs ∈ listsUpTo l k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => exact List.mem_singleton_self _
    | succ k => exact List.mem_cons_self
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hxs x List.mem_cons_self,
        List.mem_map.mpr ⟨xs, ih (by simpa using hk) fun y hy => hxs y
          (List.mem_cons_of_mem _ hy), rfl⟩⟩)

/-- A finite description of a register automaton together with its numbers of states and
registers. -/
structure Candidate (S : Type*) where
  /-- Number of control states. -/
  n : ℕ
  /-- Number of registers. -/
  r : ℕ
  /-- The description, with states `Fin n`. -/
  desc : RADesc S (Fin n) r

/-- The DRA candidates of size `m`: at most `m` states with a single initial state, between `1`
and `m` registers, and at most `m` rules, each with a guard of depth at most `m`, enumerated in
increasing order of state count `n`, initial state `q₀`, and register count `r`. -/
def candidates (S : Type*) [FinEnum S] (m : ℕ) : List (Candidate S) :=
  (List.range (m + 1)).flatMap fun n => (List.finRange n).flatMap fun q₀ =>
    ((List.range m).map (· + 1)).flatMap fun r => (List.finRange n).sublists.flatMap fun acc =>
      (listsUpTo (allRules S n r m) m).map fun rules => ⟨n, r, ⟨[q₀], acc, rules⟩⟩

/-- Every enumerated candidate has a positive number of registers. -/
theorem r_pos_of_mem_candidates {m : ℕ} {c : Candidate S} (hc : c ∈ candidates S m) :
    0 < c.r := by
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨n, -, q₀, -, _, ⟨r, -, rfl⟩, acc, -, rules, -, rfl⟩ := hc
  exact Nat.succ_pos r

omit [FinEnum S] in
theorem toRA_eq_of {Q Atom : Type*} {r : ℕ} (D : RADesc S Q r)
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (h₁ : ∀ q, q ∈ D.init ↔ q ∈ A.init)
    (h₂ : ∀ q, q ∈ D.accept ↔ q ∈ A.accept) (h₃ : ∀ t, t ∈ D.rules ↔ t ∈ A.rules) :
    D.toRA Atom = A := by
  cases A
  simp only [RADesc.toRA, RegisterAutomaton.mk.injEq]
  exact ⟨Set.ext h₁, Set.ext h₂, Set.ext h₃⟩

/-- **Completeness of the enumeration.** For every deterministic register automaton `A` over
equality atoms with finitely many control states and `r ≥ 1` registers, some enumerated candidate
has `r` registers, `Nat.card Q` states, deterministic transitions, and the same language as `A`. -/
theorem exists_mem_candidates {Q Atom : Type*} [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (hr : 0 < r) (hdet : A.IsDeterministic) :
    ∃ m, ∃ c ∈ candidates S m, c.r = r ∧ c.n = Nat.card Q ∧
      (c.desc.toRA Atom).IsDeterministic ∧ (c.desc.toRA Atom).language = A.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let A' := A.reindex e
  obtain ⟨q₀, hq₀, huniq⟩ := (A.isDeterministic_reindex e hdet).1
  let T := A'.rules_finite.toFinset
  let d : ℕ := T.sup fun t => guardDepth t.guard
  let m := n + r + d + T.card
  let desc : RADesc S (Fin n) r :=
    ⟨[q₀], (List.finRange n).filter (· ∈ A'.accept), T.toList⟩
  have hT : ∀ t, t ∈ T.toList ↔ t ∈ A'.rules := fun t => by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  have hdesc : desc.toRA Atom = A' := by
    refine toRA_eq_of desc A' (fun q => ?_) (fun q => ?_) hT
    · simp only [desc, List.mem_singleton]
      exact ⟨fun h => h ▸ hq₀, fun h => huniq q h⟩
    · simp [desc]
  refine ⟨m, ⟨n, r, desc⟩, ?_, rfl, (Nat.card_congr e).trans (Nat.card_fin n) |>.symm, ?_, ?_⟩
  · simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_sublists]
    refine ⟨n, by omega, q₀, List.mem_finRange _, r, ⟨r - 1, by omega, by omega⟩, _,
      List.filter_sublist,
      T.toList, mem_listsUpTo (by rw [Finset.length_toList]; omega) fun t ht => ?_, rfl⟩
    refine mem_allRules t ?_
    have hle : guardDepth t.guard ≤ d :=
      Finset.le_sup (f := fun t => guardDepth t.guard) (Finset.mem_toList.mp ht)
    omega
  · change (desc.toRA Atom).IsDeterministic
    rw [hdesc]
    exact A.isDeterministic_reindex e hdet
  · change (desc.toRA Atom).language = _
    rw [hdesc]
    exact A.language_reindex e

/-! ### The test and the search -/

variable {Q Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] {r r' : ℕ}

/-- The exact test of a candidate `D` against `A` and `B`: `D` is deterministic, no word of
`L(A)` is rejected by `D`, and no word of `L(B)` is accepted by `D`. -/
def test (A : RADesc S Q r) (B : RADesc S Q' r') (D : Candidate S) : Bool :=
  decide (D.desc.toRA ℕ).IsDeterministic && !A.notSubsetB D.desc && !B.interNonemptyB D.desc

theorem test_eq_true_iff_separates (A : RADesc S Q r) (B : RADesc S Q' r') (D : Candidate S) :
    test A B D = true ↔ (D.desc.toRA ℕ).IsDeterministic ∧
      (∀ w, w ∈ (A.toRA ℕ).language → w ∈ (D.desc.toRA ℕ).language) ∧
      (∀ w, w ∈ (B.toRA ℕ).language → w ∉ (D.desc.toRA ℕ).language) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hdet, hA⟩, hB⟩
    refine ⟨hdet, fun w hw => ?_, ?_⟩
    · by_contra hnot
      have := (A.notSubsetB_iff D.desc hdet).mpr ⟨w, hw, hnot⟩
      rw [hA] at this
      exact Bool.false_ne_true this
    · intro w hwB hwD
      have := (B.interNonemptyB_iff D.desc).mpr ⟨w, hwB, hwD⟩
      rw [hB] at this
      exact Bool.false_ne_true this
  · rintro ⟨hdet, hA, hB⟩
    refine ⟨⟨hdet, ?_⟩, ?_⟩
    · cases h : A.notSubsetB D.desc
      · rfl
      · obtain ⟨w, hw, hnot⟩ := (A.notSubsetB_iff D.desc hdet).mp h
        exact (hnot (hA w hw)).elim
    · cases h : B.interNonemptyB D.desc
      · rfl
      · obtain ⟨w, hwB, hwD⟩ := (B.interNonemptyB_iff D.desc).mp h
        exact (hB w hwB hwD).elim

/-- Under complementarity, a passing candidate recognizes exactly `L(A)`. -/
theorem language_eq_of_test (A : RADesc S Q r) (B : RADesc S Q' r') {D : Candidate S}
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) (h : test A B D = true) :
    (D.desc.toRA ℕ).language = (A.toRA ℕ).language := by
  obtain ⟨-, hA, hB⟩ := (test_eq_true_iff_separates A B D).mp h
  ext w
  refine ⟨fun hw => ?_, hA w⟩
  by_contra hnot
  have hwB : w ∈ (B.toRA ℕ).language := by
    rw [hc]
    exact hnot
  exact hB w hwB hw

/-- Under complementarity, every DRA candidate recognizing `L(A)` passes the test. -/
theorem test_eq_true_of (A : RADesc S Q r) (B : RADesc S Q' r') {D : Candidate S}
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) (hdet : (D.desc.toRA ℕ).IsDeterministic)
    (hL : (D.desc.toRA ℕ).language = (A.toRA ℕ).language) : test A B D = true := by
  refine (test_eq_true_iff_separates A B D).mpr ⟨hdet, fun w hw => hL ▸ hw, fun w hwB hwD => ?_⟩
  rw [hc] at hwB
  rw [hL] at hwD
  exact hwB hwD

/-- Some candidate passes the test whenever a DRA separating `L(A)` from `L(B)` exists. -/
theorem exists_test_eq_true_of_separator (A : RADesc S Q r) (B : RADesc S Q' r')
    {L : Language (S × ℕ)} (hL : IsDRARecognizable (eqStructure ℕ) L)
    (hA : ∀ w, w ∈ (A.toRA ℕ).language → w ∈ L)
    (hB : ∀ w, w ∈ (B.toRA ℕ).language → w ∉ L) :
    ∃ m, (candidates S m).any (test A B) = true := by
  obtain ⟨k, hkpos, Qd, hQd, Dra, hdet, hDL⟩ := hL
  obtain ⟨m, c, hc, -, -, hcdet, hcL⟩ := exists_mem_candidates (Atom := ℕ) Dra hkpos hdet
  refine ⟨m, List.any_eq_true.mpr ⟨c, hc, (test_eq_true_iff_separates A B c).mpr ?_⟩⟩
  rw [hcL, hDL]
  exact ⟨hcdet, hA, hB⟩

/-- **Termination under complementarity** (Theorem 1): if `L(B) = L(A)ᶜ` and both automata have
at least one register, some candidate passes the test. -/
theorem exists_test_eq_true (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r) (hr' : 0 < r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ∃ m, (candidates S m).any (test A B) = true := by
  have hA : IsNRARecognizable (eqStructure ℕ) (A.toRA ℕ).language :=
    isNRARecognizable_of_finite hr (A.toRA ℕ)
  have hB : IsNRARecognizable (eqStructure ℕ) (A.toRA ℕ).languageᶜ := by
    rw [← hc]
    exact isNRARecognizable_of_finite hr' (B.toRA ℕ)
  have hDRA := (nra_and_coNra_imp_dra hA hB).1
  refine exists_test_eq_true_of_separator A B hDRA (fun _ hw => hw) fun w hwB hwA => ?_
  rw [hc] at hwB
  exact hwB hwA

/-- Bounded search: the first candidate of `candidates S m`, for the least `m ≤ fuel` where one
exists, that passes the test. -/
def searchUpTo (A : RADesc S Q r) (B : RADesc S Q' r') : ℕ → Option (Candidate S)
  | 0 => (candidates S 0).find? (test A B)
  | fuel + 1 => (searchUpTo A B fuel).or ((candidates S (fuel + 1)).find? (test A B))

theorem test_of_searchUpTo_eq_some (A : RADesc S Q r) (B : RADesc S Q' r') {fuel : ℕ}
    {D : Candidate S} (h : searchUpTo A B fuel = some D) : test A B D = true := by
  induction fuel with
  | zero => exact List.find?_some h
  | succ fuel ih =>
    simp only [searchUpTo] at h
    cases hs : searchUpTo A B fuel with
    | none =>
      rw [hs, Option.none_or] at h
      exact List.find?_some h
    | some D' =>
      rw [hs, Option.some_or] at h
      cases h
      exact ih hs

/-- **Soundness of the bounded search.** A returned candidate is a DRA that separates `L(A)`
from `L(B)`. -/
theorem separates_of_searchUpTo_eq_some (A : RADesc S Q r) (B : RADesc S Q' r') {fuel : ℕ}
    {D : Candidate S} (h : searchUpTo A B fuel = some D) :
    (D.desc.toRA ℕ).IsDeterministic ∧
      (∀ w, w ∈ (A.toRA ℕ).language → w ∈ (D.desc.toRA ℕ).language) ∧
      (∀ w, w ∈ (B.toRA ℕ).language → w ∉ (D.desc.toRA ℕ).language) :=
  (test_eq_true_iff_separates A B D).mp (test_of_searchUpTo_eq_some A B h)

theorem searchUpTo_isSome_of_le (A : RADesc S Q r) (B : RADesc S Q' r') {m fuel : ℕ}
    (hm : (candidates S m).any (test A B) = true) (hle : m ≤ fuel) :
    (searchUpTo A B fuel).isSome := by
  induction hle with
  | refl =>
    cases m with
    | zero =>
      simp only [searchUpTo]
      exact List.find?_isSome.mpr (List.any_eq_true.mp hm)
    | succ m =>
      simp only [searchUpTo, Option.isSome_or]
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.find?_isSome.mpr (List.any_eq_true.mp hm)))
  | step _ ih =>
    simp only [searchUpTo, Option.isSome_or]
    exact Bool.or_eq_true_iff.mpr (Or.inl ih)

/-- **Semi-decision of DRA separability.** If some DRA separates `L(A)` from `L(B)`, the bounded
search succeeds for all large enough fuel. -/
theorem searchUpTo_isSome_of_separator (A : RADesc S Q r) (B : RADesc S Q' r')
    {L : Language (S × ℕ)} (hL : IsDRARecognizable (eqStructure ℕ) L)
    (hA : ∀ w, w ∈ (A.toRA ℕ).language → w ∈ L)
    (hB : ∀ w, w ∈ (B.toRA ℕ).language → w ∉ L) :
    ∃ N, ∀ fuel ≥ N, (searchUpTo A B fuel).isSome := by
  obtain ⟨m, hm⟩ := exists_test_eq_true_of_separator A B hL hA hB
  exact ⟨m, fun _ hfuel => searchUpTo_isSome_of_le A B hm hfuel⟩

/-- **Effective Theorem 1.** Given complementary equality-atom NRA `A` and `B` (each with at
least one register), returns a DRA candidate recognizing `L(A)`: the first passing candidate in
the enumeration. The search terminates because a passing candidate exists
(`exists_test_eq_true`). -/
def synthesize (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r) (hr' : 0 < r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) : Candidate S :=
  have h := exists_test_eq_true A B hr hr' hc
  ((candidates S (Nat.find h)).find? (test A B)).get
    (List.find?_isSome.mpr (List.any_eq_true.mp (Nat.find_spec h)))

theorem test_synthesize (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r) (hr' : 0 < r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    test A B (synthesize A B hr hr' hc) = true :=
  List.find?_some (Option.some_get _).symm

/-- The synthesized automaton is deterministic. -/
theorem synthesize_isDeterministic (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r)
    (hr' : 0 < r') (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ((synthesize A B hr hr' hc).desc.toRA ℕ).IsDeterministic :=
  ((test_eq_true_iff_separates A B _).mp (test_synthesize A B hr hr' hc)).1

/-- The synthesized automaton has at least one register, as a DRA of Section 2 does. -/
theorem synthesize_r_pos (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r) (hr' : 0 < r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    0 < (synthesize A B hr hr' hc).r := by
  have h := exists_test_eq_true A B hr hr' hc
  exact r_pos_of_mem_candidates (m := Nat.find h)
    (List.mem_of_find?_eq_some (Option.some_get _).symm)

/-- The synthesized automaton recognizes `L(A)`. -/
theorem synthesize_language (A : RADesc S Q r) (B : RADesc S Q' r') (hr : 0 < r) (hr' : 0 < r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ((synthesize A B hr hr' hc).desc.toRA ℕ).language = (A.toRA ℕ).language :=
  language_eq_of_test A B hc (test_synthesize A B hr hr' hc)

end Cslib.Automata.Register.EffectiveSynthesis
