/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo

/-!
# A four-state DFAO for the second meta-automatic sequence

At each natural number, the second meta-automatic sequence is the parity of the state
reached from state `0` by reading the base-four digits most significant first. For zero the
input is empty. The transition table is also the table of images of the four-letter morphism,
so the morphism recurrence identifies the state reached after processing each digit.

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer Sequences
  29 (2026), Article 26.4.1, pp. 1–23. Theorem 22 (p. 13) gives the DFAO and Corollary 23
  (p. 13) gives the morphism. The proof uses the morphism recurrence from
  `MetaMathlibExt.metaAutomaticTwo_morphism_coding`.
-/

namespace MetaMathlibExt

/-- **A four-state automaton computing $\mathcal{M}_2$.** Let
$\delta : \{0, 1, 2, 3\} \times \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ be the map for which the word
$\delta(q, 0)\,\delta(q, 1)\,\delta(q, 2)\,\delta(q, 3)$ is $0132$ for $q = 0$, $2310$ for $q = 1$,
$3201$ for $q = 2$ and $1023$ for $q = 3$. For every natural number $n$, the meta-automatic
sequence $\mathcal{M}_2$, read as taking values in $\{0, 1\}$, satisfies
$\mathcal{M}_2(n) = q \bmod 2$, where $q$ is the state reached from the state $0$ by reading the
base-$4$ digits of $n$ with $\delta$, most significant digit first (for $n = 0$ no digit is read,
so $q = 0$).

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 22 (`jis-2026-26.4.1-thm-22`). -/
public theorem metaAutomaticTwo_dfao (n : ℕ) :
    metaAutomaticTwo n = decide (((Nat.digits 4 n).reverse.foldl
      (fun q d => ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0)
      0) % 2 = 1) := by
  obtain ⟨w, hw₀, hwstep, hwout⟩ := metaAutomaticTwo_morphism_coding
  let step (q d : ℕ) : ℕ :=
    ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0
  have hfold (m : ℕ) : (Nat.digits 4 m).reverse.foldl step 0 = w m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Nat.digits_zero, hw₀]
      · have hq : m / 4 < m := Nat.div_lt_self hm (by decide)
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 4) hm.ne', List.reverse_cons,
          List.foldl_append, ih _ hq]
        change step (w (m / 4)) (m % 4) = w m
        have h := hwstep (m / 4) (m % 4) (Nat.mod_lt _ (by decide))
        rw [Nat.div_add_mod] at h
        exact h.symm
  change metaAutomaticTwo n = decide (((Nat.digits 4 n).reverse.foldl step 0) % 2 = 1)
  rw [hfold, hwout]

end MetaMathlibExt
