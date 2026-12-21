/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA

/-!
# A four-state automaton for repetitions of $010$

A binary word is represented by a list of Booleans, with `false` for $0$ and `true` for $1$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction
to Theory of Computation*, 29 August 2024, Definitions 2.2.1–2.2.2, pp. 24–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The authors specify a
finite transition table and acceptance by the last state. The specific four-state machine for
repetitions of $010$ is constructed and verified here.
-/

@[expose] public section

open scoped Computability

namespace DFA

/-- **The four-state automaton for $010$ blocks.** Over the binary alphabet, the start state
and sole accepting state is $0$. The transitions $0 \xrightarrow{0} 1$,
$1 \xrightarrow{1} 2$, and $2 \xrightarrow{0} 0$ trace one block. Every other transition
goes to state $3$, including both transitions from $3$ itself.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction
to Theory of Computation*, 29 August 2024, Definitions 2.2.1–2.2.2, pp. 24–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The authors specify a
finite transition table and acceptance by the last state. The cycle and the transitions into the
rejecting sink are specified here. -/
def repeated010 : DFA Bool (Fin 4) where
  start := 0
  accept := {0}
  step
    | 0, false => 1
    | 1, true => 2
    | 2, false => 0
    | _, _ => 3

private theorem sink_rejects (w : List Bool) : repeated010.evalFrom 3 w ≠ 0 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> exact ih

private theorem mem_kstar_of_repeated010_accepts : ∀ w : List Bool,
    w ∈ repeated010.accepts → w ∈ ({[false, true, false]} : Language Bool)∗
  | [], _ => Language.nil_mem_kstar _
  | true :: w, h => (sink_rejects w h).elim
  | [false], h => absurd h (by decide : (1 : Fin 4) ≠ 0)
  | false :: false :: w, h => (sink_rejects w h).elim
  | [false, true], h => absurd h (by decide : (2 : Fin 4) ≠ 0)
  | false :: true :: true :: w, h => (sink_rejects w h).elim
  | false :: true :: false :: w, h => by
    have hw := mem_kstar_of_repeated010_accepts w h
    exact (mul_kstar_le_kstar (a := ({[false, true, false]} : Language Bool)))
      (Language.append_mem_mul (a := [false, true, false]) rfl hw)

/-- **Language of the four-state automaton for $010$ blocks.** The binary automaton that
starts and accepts only at state $0$, follows the cycle labelled $010$, and sends mismatches
to a rejecting sink accepts exactly the concatenations $(010)^n$ for $n \ge 0$, including
the empty word when $n=0$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The exact language of this four-state
machine, including the empty word, is proved here. -/
theorem accepts_repeated010 : repeated010.accepts = ({[false, true, false]} : Language Bool)∗ := by
  apply Language.ext
  intro w
  constructor
  · exact mem_kstar_of_repeated010_accepts w
  · intro hw
    exact repeated010.evalFrom_of_pow (s := 0) rfl hw

end DFA
