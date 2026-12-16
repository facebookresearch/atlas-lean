/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.NominalAlphabet

namespace Cslib.Automata.Register.NominalAlphabetTests

open Cslib.Nominal Cslib.Automata.Register.Nominal

/-! ### A worked alphabet with two atoms per letter

Letters are pairs `(a, b)` of atoms of `ℕ`, with `π • (a, b) = (π a, π b)`. The language `pairL`
consists of the nonempty words whose first letter `(a, b)` is followed later by a letter whose
first component is `b`. Both components of a letter matter: `(1, 5) (5, 0)` lies in `pairL` and
`(1, 5) (0, 5)` does not. Such an alphabet is not of the form `S × Atoms`. -/

/-- The language of the worked example. -/
private def pairL : Language (ℕ × ℕ) :=
  {w | ∃ x t, w = x :: t ∧ ∃ y ∈ t, y.1 = x.2}

/-- States: `none` before the first letter, `some (some b)` while waiting for a letter with first
component `b`, and `some none` after one has been read. -/
private abbrev PState := Option (Option ℕ)

/-- The deterministic transition function. -/
private def pδ : PState → ℕ × ℕ → PState
  | none, x => some (some x.2)
  | some none, _ => some none
  | some (some b), y => if y.1 = b then some none else some (some b)

private theorem pδ_smul (π : Equiv.Perm ℕ) (q : PState) (a : ℕ × ℕ) :
    pδ (π • q) (π • a) = π • pδ q a := by
  rcases q with _ | _ | b
  · rfl
  · rfl
  · change (if π a.1 = π b then some none else some (some (π b))) =
      π • (if a.1 = b then some none else some (some b))
    by_cases h : a.1 = b
    · simp [h]
    · simp [h, π.injective.ne h]

private theorem smul_eq_fixed_iff {π : Equiv.Perm ℕ} {q c : PState} (hc : π • c = c) :
    π • q = c ↔ q = c := by
  constructor
  · intro h
    have := congrArg (π⁻¹ • ·) h
    simp only [inv_smul_smul] at this
    rw [this, inv_smul_eq_iff]
    exact hc.symm
  · rintro rfl
    exact hc

private theorem pstate_orbitFinite :
    OrbitFinite (Equiv.Perm ℕ) ℕ (Set.univ : Set PState) := by
  classical
  refine (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨3, {none, some none, some (some 0)}, by decide, by simp, ?_⟩
  rintro (_ | _ | b) -
  · exact ⟨none, by simp, MulAction.mem_orbit_self _⟩
  · exact ⟨some none, by simp, MulAction.mem_orbit_self _⟩
  · refine ⟨some (some 0), by simp, Equiv.swap 0 b, ?_⟩
    simp

/-- The deterministic automaton with acceptance set `F`, as a nominal NFA. -/
private def pNFA (F : Set PState) (hF : ∀ (π : Equiv.Perm ℕ) q, π • q ∈ F ↔ q ∈ F) :
    NominalNFA ℕ (ℕ × ℕ) PState where
  step q a := {pδ q a}
  start := {none}
  accept := F
  start_equivariant π q := smul_eq_fixed_iff (q := q) (c := none) rfl
  accept_equivariant := hF
  step_equivariant π q a q' := by
    change π • q' = pδ (π • q) (π • a) ↔ q' = pδ q a
    rw [pδ_smul]
    exact smul_left_cancel_iff π
  start_finite := Set.finite_singleton _
  step_finite _ _ := Set.finite_singleton _
  orbitFinite := pstate_orbitFinite

private theorem pNFA_evalFrom {F : Set PState} {hF : ∀ (π : Equiv.Perm ℕ) q, π • q ∈ F ↔ q ∈ F}
    (w : List (ℕ × ℕ)) (q : PState) : (pNFA F hF).evalFrom {q} w = {w.foldl pδ q} := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [NFA.evalFrom_cons]
    have hstep : (pNFA F hF).stepSet {q} a = {pδ q a} := by
      ext x
      simp [pNFA]
    rw [hstep, ih]
    rfl

private theorem mem_pNFA_accepts {F : Set PState} {hF : ∀ (π : Equiv.Perm ℕ) q, π • q ∈ F ↔ q ∈ F}
    (w : List (ℕ × ℕ)) : w ∈ (pNFA F hF).accepts ↔ w.foldl pδ none ∈ F := by
  rw [NFA.mem_accepts]
  change (∃ S ∈ F, S ∈ (pNFA F hF).evalFrom {none} w) ↔ _
  rw [pNFA_evalFrom]
  simp

private theorem foldl_found (t : List (ℕ × ℕ)) : t.foldl pδ (some none) = some none := by
  induction t with
  | nil => rfl
  | cons y t ih => exact ih

private theorem foldl_wait (b : ℕ) (t : List (ℕ × ℕ)) :
    t.foldl pδ (some (some b)) = some none ↔ ∃ y ∈ t, y.1 = b := by
  induction t with
  | nil => simp
  | cons y t ih =>
    change t.foldl pδ (if y.1 = b then some none else some (some b)) = some none ↔ _
    by_cases h : y.1 = b
    · simp only [h, ite_true, foldl_found, List.mem_cons, true_iff]
      exact ⟨y, Or.inl rfl, h⟩
    · simp only [h, ite_false, ih, List.mem_cons]
      constructor
      · rintro ⟨z, hz, hzb⟩
        exact ⟨z, Or.inr hz, hzb⟩
      · rintro ⟨z, rfl | hz, hzb⟩
        · exact absurd hzb h
        · exact ⟨z, hz, hzb⟩

private def acceptFound : Set PState := {some none}

private theorem acceptFound_eqv (π : Equiv.Perm ℕ) (q : PState) :
    π • q ∈ acceptFound ↔ q ∈ acceptFound :=
  smul_eq_fixed_iff (c := some none) rfl

private def acceptNotFound : Set PState := {q | q ≠ some none}

private theorem acceptNotFound_eqv (π : Equiv.Perm ℕ) (q : PState) :
    π • q ∈ acceptNotFound ↔ q ∈ acceptNotFound :=
  not_congr (smul_eq_fixed_iff (c := some none) rfl)

/-- The automaton for `pairL`. -/
private def pairA : NominalNFA ℕ (ℕ × ℕ) PState := pNFA acceptFound acceptFound_eqv

/-- The automaton for the complement of `pairL`. -/
private def pairB : NominalNFA ℕ (ℕ × ℕ) PState := pNFA acceptNotFound acceptNotFound_eqv

private theorem pairA_accepts : pairA.accepts = pairL := by
  ext w
  change w ∈ (pNFA acceptFound acceptFound_eqv).accepts ↔ w ∈ pairL
  rw [mem_pNFA_accepts]
  change w.foldl pδ none = some none ↔ _
  cases w with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨x, t, h, -⟩
      cases h
  | cons x t =>
    change t.foldl pδ (some (some x.2)) = some none ↔ _
    rw [foldl_wait]
    constructor
    · exact fun h => ⟨x, t, rfl, h⟩
    · rintro ⟨x', t', h, hy⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact hy

private theorem pairB_accepts : pairB.accepts = pairA.acceptsᶜ := by
  ext w
  change w ∈ (pNFA acceptNotFound acceptNotFound_eqv).accepts ↔
    w ∉ (pNFA acceptFound acceptFound_eqv).accepts
  rw [mem_pNFA_accepts, mem_pNFA_accepts]
  rfl

-- Both slots of a letter matter.
example : [((1 : ℕ), (5 : ℕ)), (5, 0)] ∈ pairL := ⟨(1, 5), [(5, 0)], rfl, (5, 0), by simp, rfl⟩

example : [((1 : ℕ), (5 : ℕ)), (0, 5)] ∉ pairL := by
  rintro ⟨x, t, h, y, hy, hyx⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  simp only [List.mem_singleton] at hy
  subst hy
  simp at hyx

example : ([] : List (ℕ × ℕ)) ∉ pairL := by
  rintro ⟨x, t, h, -⟩
  cases h

-- The empty word lies in the complement, which `pairB` accepts.
example : ([] : List (ℕ × ℕ)) ∈ pairB.accepts := by
  rw [pairB_accepts, pairA_accepts]
  rintro ⟨x, t, h, -⟩
  cases h

-- End to end: Theorem 1 over this alphabet gives an orbit-finite equivariant deterministic
-- automaton for `pairL`.
example : ∃ (Q : Type) (_ : MulAction (Equiv.Perm ℕ) Q) (D : DFA (ℕ × ℕ) Q),
    D.accepts = pairL ∧
    (∀ π : Equiv.Perm ℕ, π • D.start = D.start) ∧
    (∀ (π : Equiv.Perm ℕ) (q : Q) (a : ℕ × ℕ), D.step (π • q) (π • a) = π • D.step q a) ∧
    (∀ (π : Equiv.Perm ℕ) (q : Q), π • q ∈ D.accept ↔ q ∈ D.accept) ∧
    OrbitFinite (Equiv.Perm ℕ) ℕ (Set.univ : Set Q) := by
  rw [← pairA_accepts]
  exact exists_orbitFinite_dfa_of_nominalNFA_compl pairA pairB pairB_accepts

/-! ### Generic sanity checks -/

-- Words over a nominal alphabet are finitely supported.
example : PermNominalSet ℕ (NomWord (ℕ × ℕ)) := inferInstance

-- The Myhill–Nerode automaton recognizes the language.
example (L : Language (ℕ × ℕ)) (hL : IsEquivariantLanguage (Equiv.Perm ℕ) L) :
    (nomNerodeDFA L hL).accepts = L :=
  nomNerodeDFA_accepts

end Cslib.Automata.Register.NominalAlphabetTests
