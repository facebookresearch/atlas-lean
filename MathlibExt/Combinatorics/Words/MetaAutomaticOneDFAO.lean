/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Words.MetaAutomaticOneInitialValues

/-!
# A four-state DFAO for the first meta-automatic sequence

The state is the encoded pair $(\mathcal{M}_1(n), b(n))$, where
$b(n) = \mathcal{M}_1(2n + 1 - \mathcal{M}_1(n))$. The joint recurrence gives the transitions
at positive indices, and the four transitions from the initial pair are checked separately.
The same transitions give a least-significant-digit-first automaton by storing a composition
of state maps, so it works on every representation, including those padded with high zeros.

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer Sequences
  29 (2026), Article 26.4.1, pp. 1–23. Lemma 12 and Theorem 13 (§3.1, pp. 8–10).
  The proof uses `MetaMathlibExt.metaAutomaticOne_pair_closure` for Lemma 12.
* The function-state construction follows the argument of `auto_of_morphic` in
  `MathlibExt.Combinatorics.Words.CobhamUniformMorphism` (using a single fold invariant
  rather than the separate private `foldlEq` and `morphComp_val` lemmas).
-/

namespace MetaMathlibExt

private def companion (n : ℕ) : Bool :=
  metaAutomaticOne (2 * n + 1 - (metaAutomaticOne n).toNat)

-- The first coordinate is the low bit; a true second coordinate contributes no high bit.
private def encodePair (p : Bool × Bool) : Fin 4 :=
  match p with
  | (false, true) => 0
  | (true, true) => 1
  | (false, false) => 2
  | (true, false) => 3

private def stateAt (n : ℕ) : Fin 4 := encodePair (metaAutomaticOne n, companion n)

private def tableEntry (q d : ℕ) : ℕ :=
  ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD d 0

private def transition (q d : Fin 4) : Fin 4 :=
  ⟨tableEntry q.val d.val, by fin_cases q <;> fin_cases d <;> decide⟩

private theorem stateAt_zero : stateAt 0 = 0 := by
  obtain ⟨h0, h1⟩ := metaAutomaticOne_initial_values
  simp [stateAt, companion, h0, h1, encodePair]

private theorem stateAt_output (n : ℕ) :
    metaAutomaticOne n = decide ((stateAt n).val % 2 = 1) := by
  unfold stateAt
  cases metaAutomaticOne n <;> cases companion n <;> rfl

private theorem stateAt_append_digit (n : ℕ) (d : Fin 4) :
    stateAt (4 * n + d.val) = transition (stateAt n) d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · fin_cases d <;> decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := metaAutomaticOne_pair_closure companion (fun _ => rfl) n hn
  let affine (p : Bool × Bool) (d : Fin 4) : Bool × Bool :=
    match d.val with
    | 0 => p
    | 1 => (!p.1, xor p.1 p.2)
    | 2 => (p.2, !p.1)
    | _ => (!p.2, !xor p.1 p.2)
  have htable (p : Bool × Bool) (d : Fin 4) :
      transition (encodePair p) d = encodePair (affine p d) := by
    obtain ⟨x, y⟩ := p
    cases x <;> cases y <;> fin_cases d <;> rfl
  change encodePair (metaAutomaticOne (4 * n + d.val), companion (4 * n + d.val)) =
    transition (encodePair (metaAutomaticOne n, companion n)) d
  rw [htable]
  fin_cases d
  · change encodePair (metaAutomaticOne (4 * n + 0), companion (4 * n + 0)) =
      encodePair (metaAutomaticOne n, companion n)
    simpa only [Nat.add_zero] using congrArg encodePair h0
  · exact congrArg encodePair h1
  · exact congrArg encodePair h2
  · exact congrArg encodePair h3

private theorem stateAt_digits (n : ℕ) :
    (Nat.digits 4 n).reverse.foldl tableEntry 0 = (stateAt n).val := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.digits_zero, stateAt_zero]
    have hdiv := Nat.div_lt_self hn (by decide : 1 < 4)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 4) hn.ne', List.reverse_cons,
      List.foldl_append, ih _ hdiv]
    let d : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
    have he := congrArg Fin.val (stateAt_append_digit (n / 4) d)
    change (stateAt (4 * (n / 4) + n % 4)).val = tableEntry (stateAt (n / 4)).val (n % 4) at he
    rw [Nat.div_add_mod] at he
    exact he.symm

private theorem automaticFromTransitions : IsKAutomaticSequence 4 metaAutomaticOne := by
  classical
  let e := Fintype.equivFin (Fin 4 → Fin 4)
  -- A low digit acts on the state supplied by the unread higher digits.
  let step (g : Fin (Fintype.card (Fin 4 → Fin 4))) (d : Fin 4) :=
    e (fun q => e.symm g (transition q d))
  have run (ds : List (Fin 4)) (g : Fin (Fintype.card (Fin 4 → Fin 4))) :
      e.symm (ds.foldl step g) 0 = e.symm g (stateAt (baseWordValueLSD ds)) := by
    induction ds generalizing g with
    | nil =>
      change e.symm g 0 = e.symm g (stateAt 0)
      rw [stateAt_zero]
    | cons d ds ih =>
      rw [List.foldl_cons, ih]
      simp only [step, Equiv.symm_apply_apply]
      change e.symm g (transition (stateAt (baseWordValueLSD ds)) d) =
        e.symm g (stateAt (d.val + 4 * baseWordValueLSD ds))
      rw [Nat.add_comm d.val, stateAt_append_digit]
  refine ⟨by decide, _, Fintype.card_pos_iff.mpr ⟨id⟩, e id, step,
    fun g => decide ((e.symm g 0).val % 2 = 1), ?_⟩
  intro n ds hds
  change decide ((e.symm (ds.foldl step (e id)) 0).val % 2 = 1) = metaAutomaticOne n
  rw [run, hds, Equiv.symm_apply_apply]
  exact (stateAt_output n).symm

/-- **An automaton for the meta-automatic sequence $\mathcal{M}_1$.** The meta-automatic sequence
$\mathcal{M}_1$ is $4$-automatic. Moreover, let $\delta$ be the transition map on the states
$\{0, 1, 2, 3\}$ and the digits $\{0, 1, 2, 3\}$ given by $\delta(0, \cdot) = 0112$,
$\delta(1, \cdot) = 1230$, $\delta(2, \cdot) = 2301$ and $\delta(3, \cdot) = 3023$, where the
symbol at position $d$ (counted from $0$) of the word listed for $q$ is $\delta(q, d)$. For every
$n \in \mathbb{N}$, let $q_n$ be the state reached by starting in state $0$ and reading the
base-$4$ digits of $n$ with $\delta$, most significant digit first (no digits when $n = 0$).
Then, reading the values of $\mathcal{M}_1$ as $0$ and $1$, $\mathcal{M}_1(n) = q_n \bmod 2$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 13 (`jis-2026-26.4.1-thm-13`). -/
public theorem metaAutomaticOne_dfao :
    IsKAutomaticSequence 4 metaAutomaticOne ∧
      ∀ n, metaAutomaticOne n = decide (((Nat.digits 4 n).reverse.foldl
        (fun q d => ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD d 0)
        0) % 2 = 1) := by
  refine ⟨automaticFromTransitions, fun n => ?_⟩
  change metaAutomaticOne n = decide (((Nat.digits 4 n).reverse.foldl tableEntry 0) % 2 = 1)
  rw [stateAt_digits]
  exact stateAt_output n

end MetaMathlibExt
