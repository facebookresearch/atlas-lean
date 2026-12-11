/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Computability.Language
public import Mathlib.Data.Set.Card

/-!
# Cellular automata with communication functions, and their communication bounds

A cellular automaton $\langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ in the sense of Kutrib and
Malcher is a line of cells $1, \dots, n$, one per letter of an input word $w = a_1 \cdots a_n$,
cell $i$ starting in the state $a_i$. At each step a cell in state $s$ sends $b_l(s)$ to its left
and $b_r(s)$ to its right neighbor, $\bot$ meaning that nothing is sent, and takes the state
$\delta(x, s, y)$, where $x$ and $y$ are the symbols it receives from the left and from the right;
the two outer cells receive the boundary symbol $\#$ on their free input lines once, at the first
step. An input is accepted when the leftmost cell is in an accepting state at some time. A one-way
automaton (OCA) has $b_r$ constantly $\bot$, and its leftmost cell receives no boundary symbol. A
communication between cells $i$ and $i + 1$ happens at a step at which one of them sends the other
something; the largest number of communications on one link, $\mathrm{mcomm}$, and their total,
$\mathrm{scomm}$ (the source writes $\mathrm{mcom}$ and $\mathrm{scom}$), are counted over the
steps before the time bound, and bounding them defines the classes $\mathrm{MC}(f)$-OCA and
$\mathrm{SC}(f)$-OCA.

## Main definitions

* `Cslib.Computability.CellularAcceptor`: cellular automata
  $\langle S, F, A, B, \#, b_l, b_r, \delta\rangle$, with `CellularAcceptor.LineSymbol` the set
  $B \cup \{\#, \bot\}$ of symbols a cell receives.
* `CellularAcceptor.state`: the computation on an input, of a two-way or a one-way automaton.
* `CellularAcceptor.language`, `CellularAcceptor.HasTimeComplexity` and
  `CellularAcceptor.IsRealTime`: the accepted language, time complexity and real time.
* `CellularAcceptor.IsOneWay`: $b_r$ is constantly $\bot$.
* `CellularAcceptor.com`, `CellularAcceptor.mcomm` and `CellularAcceptor.scomm`: numbers of
  communications.
* `CellularAcceptor.MaxCommBounded`, `CellularAcceptor.SumCommBounded`,
  `CellularAcceptor.IsMCOCA` and `CellularAcceptor.IsSCOCA`: communication bounds, and the classes
  $\mathrm{MC}(f)$-OCA and $\mathrm{SC}(f)$-OCA.

The bounded languages of the same section, $L \subseteq a_1^* \cdots a_k^*$ for distinct letters,
are `Cslib.Language.IsDistinctLetterBounded` in `CSLibExt.Computability.Languages.Slender`.

## Implementation notes

* The one-way convention for the leftmost cell changes the computation, so `state`, and every
  notion built on it, takes a flag `oneWay : Bool`: a one-way automaton is an automaton with
  `IsOneWay`, run with `oneWay = true`.
* Cells are numbered from `1`, as in the source. `state` also gives values at the other indices,
  which no cell reads.
* Acceptance counts time `0`, and the maximum over the links of an input of length at most `1`,
  which has none, is `0`.

## References

* Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
  Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
  Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer
  Science 3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, whose
  numbering is used: Definition 1 and the definitions of Section 2 (configurations, acceptance,
  one-way automata, communication bounds).
-/

@[expose] public section

open Asymptotics Filter

namespace Cslib.Computability

/-- **Symbols received by a cell.** `LineSymbol B` is the set $B \cup \{\#, \bot\}$ of symbols
that a cell receives on an input line: the boundary symbol $\#$ (`boundary`), or a message
$x \in B \cup \{\bot\}$ (`msg x`), where $\bot$ means no message. The boundary symbol is
neither a symbol of $B$ nor $\bot$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, Definition 1. -/
inductive CellularAcceptor.LineSymbol (B : Type*) where
  /-- The boundary symbol $\#$. -/
  | boundary
  /-- A message $x \in B \cup \{\bot\}$, $\bot$ meaning no message. -/
  | msg (x : WithBot B)

open CellularAcceptor in
/-- **Cellular automaton with communication functions.** A cellular automaton
$\langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ has a finite set $S$ of cell states (the type
`S`), a set $F \subseteq S$ of accepting states, a nonempty set $A \subseteq S$ of input symbols
(so $S$ is nonempty too), a set $B$ of communication symbols (the type `B`), the boundary symbol
$\# \notin B$ (`LineSymbol.boundary`), communication functions $b_l, b_r : S \to B \cup \{\bot\}$
giving the symbol that a cell in state $s$ sends to its left and to its right neighbor, $\bot$
meaning that nothing is sent, and a local transition function
$\delta : (B \cup \{\#, \bot\}) \times S \times (B \cup \{\#, \bot\}) \to S$, here curried.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, Definition 1. -/
structure CellularAcceptor (S B : Type*) [Finite S] where
  /-- The set $F \subseteq S$ of accepting states. -/
  accept : Set S
  /-- The set $A \subseteq S$ of input symbols. -/
  input : Set S
  /-- The set $A$ of input symbols is nonempty. -/
  input_nonempty : input.Nonempty
  /-- $b_l(s)$: the symbol a cell in state $s$ sends to its left neighbor, $\bot$ for none. -/
  bl : S → WithBot B
  /-- $b_r(s)$: the symbol a cell in state $s$ sends to its right neighbor, $\bot$ for none. -/
  br : S → WithBot B
  /-- The local transition function: `δ x s y` is the next state of a cell in state $s$ that
  receives $x$ from the left and $y$ from the right. -/
  δ : LineSymbol B → S → LineSymbol B → S

namespace CellularAcceptor

/-- **Computation of a cellular automaton.** On a word $w = a_1 \cdots a_n$ over $S$,
`M.state oneWay w t i` is the state $c_t(i)$ of cell $i$ at time $t$, the cells being
$1, \dots, n$: $c_0(i) = a_i$ and $c_{t+1}(i) = \delta(x_t(i), c_t(i), y_t(i))$, where cell $i$
receives $x_t(i) = b_r(c_t(i - 1))$ from the left if $i \ge 2$ and $y_t(i) = b_l(c_t(i + 1))$
from the right if $i \le n - 1$. The outer cells receive the boundary symbol once, at the first
step: $x_0(1) = \#$, $x_t(1) = \bot$ for $t \ge 1$, $y_0(n) = \#$ and $y_t(n) = \bot$ for $t \ge 1$;
for $n = 1$ the single cell is both. If `oneWay` is `true`, the leftmost cell receives no boundary
symbol: $x_t(1) = \bot$ for every $t$. The function also gives states at the indices
$i \notin \{1, \dots, n\}$, which are not cells: cells $1, \dots, n$ never read them.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (configurations, one-way automata). -/
noncomputable def state {S B : Type*} [Finite S] (M : CellularAcceptor S B) (oneWay : Bool)
    (w : List S) : ℕ → ℕ → S
  | 0, i => w.getD (i - 1) M.input_nonempty.some
  | t + 1, i =>
    M.δ (if i = 1 then (if t = 0 ∧ oneWay = false then .boundary else .msg ⊥)
        else .msg (M.br (state M oneWay w t (i - 1))))
      (state M oneWay w t i)
      (if i = w.length then (if t = 0 then .boundary else .msg ⊥)
        else .msg (M.bl (state M oneWay w t (i + 1))))

variable {S B : Type*} [Finite S] (M : CellularAcceptor S B)

/-- **Language accepted by a cellular automaton.** The language $L(M)$ accepted by $M$: a word $w$
over $S$ belongs to it if $w$ is a nonempty word over the input symbols, $w \in A^+$, and the
leftmost cell is in an accepting state at some time $t \ge 0$, time $0$ included: $c_t(1) \in F$,
where $c$ is the computation `M.state oneWay w` (the two-way run, or for `oneWay = true` the
one-way run, whose leftmost cell receives no boundary symbol).

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (acceptance). -/
def language (oneWay : Bool) : Language S :=
  {w | w ≠ [] ∧ (∀ a ∈ w, a ∈ M.input) ∧ ∃ t, M.state oneWay w t 1 ∈ M.accept}

/-- **Time complexity of a cellular automaton.** For $t : \mathbb{N} \to \mathbb{N}$, $M$ has time
complexity $t$ if $t(n) \ge n$ for every $n$ and every accepted word $w$ is accepted within
$t(|w|)$ steps: for every $w \in L(M)$, the language `M.language oneWay`, there is a time
$j \le t(|w|)$ with $c_j(1) \in F$, where $c$ is the computation `M.state oneWay w` (the two-way
run, or for `oneWay = true` the one-way run, whose leftmost cell receives no boundary symbol).

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (acceptance). -/
def HasTimeComplexity (oneWay : Bool) (t : ℕ → ℕ) : Prop :=
  (∀ n, n ≤ t n) ∧ ∀ w ∈ M.language oneWay, ∃ j ≤ t w.length, M.state oneWay w j 1 ∈ M.accept

/-- **Real-time cellular automaton.** $M$ works in real time if it has time complexity $t(n) = n$:
every $w \in L(M)$, the language `M.language oneWay`, is accepted within $|w|$ steps of the
computation `M.state oneWay w` (the two-way run, or for `oneWay = true` the one-way run, whose
leftmost cell receives no boundary symbol).

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2. -/
def IsRealTime (oneWay : Bool) : Prop :=
  M.HasTimeComplexity oneWay id

/-- **One-way communication in a cellular automaton.** $b_r(s) = \bot$ for every state $s$: no cell
sends anything to its right neighbor. A one-way cellular automaton (OCA) is an automaton with this
property whose leftmost cell receives no boundary symbol, that is, one run with `oneWay = true` in
`state`.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (one-way automata). -/
def IsOneWay : Prop :=
  ∀ s, M.br s = ⊥

/-- **Number of communications on a link.** On an input $w$, $\mathrm{com}(i, t)$ is the number
of steps $j$ with $0 \le j < t$ at which a communication between cells $i$ and $i + 1$ happens,
that is, at which $b_r(c_j(i)) \ne \bot$ or $b_l(c_j(i + 1)) \ne \bot$, where $c$ is the
computation `M.state oneWay w` (the two-way run, or for `oneWay = true` the one-way run, whose
leftmost cell receives no boundary symbol).

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
noncomputable def com (oneWay : Bool) (w : List S) (i t : ℕ) : ℕ :=
  {j : ℕ | j < t ∧
    (M.br (M.state oneWay w j i) ≠ ⊥ ∨ M.bl (M.state oneWay w j (i + 1)) ≠ ⊥)}.ncard

/-- **Largest number of communications on a link.** For $t : \mathbb{N} \to \mathbb{N}$ and an
input $w$, with $\mathrm{com}$ counted on the computation `M.state oneWay w` (the two-way run, or
for `oneWay = true` the one-way run, whose leftmost cell receives no boundary symbol), only the
steps before $t(|w|)$ count:
$\mathrm{mcomm}(w) = \max \{\mathrm{com}(i, t(|w|)) \mid 1 \le i \le |w| - 1\}$, where the
maximum over no links, for $|w| \le 1$, is $0$. The source writes $\mathrm{mcom}$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
noncomputable def mcomm (oneWay : Bool) (t : ℕ → ℕ) (w : List S) : ℕ :=
  (Finset.Icc 1 (w.length - 1)).sup fun i => M.com oneWay w i (t w.length)

/-- **Total number of communications.** For $t : \mathbb{N} \to \mathbb{N}$ and an input $w$,
with $\mathrm{com}$ counted on the computation `M.state oneWay w` (the two-way run, or for
`oneWay = true` the one-way run, whose leftmost cell receives no boundary symbol), only the steps
before $t(|w|)$ count: $\mathrm{scomm}(w) = \sum_{i=1}^{|w|-1} \mathrm{com}(i, t(|w|))$, which is
$0$ for $|w| \le 1$. The source writes $\mathrm{scom}$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
noncomputable def scomm (oneWay : Bool) (t : ℕ → ℕ) (w : List S) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (w.length - 1), M.com oneWay w i (t w.length)

/-- **Max communication bounded automaton.** For $t, f : \mathbb{N} \to \mathbb{N}$, $M$ is max
communication bounded by $f$, with time complexity $t$, if $M$ has time complexity $t$ and every
$w \in L(M)$, the language `M.language oneWay`, has $\mathrm{mcomm}(w) \le f(|w|)$, the
communications being counted over the steps before $t(|w|)$ of the computation `M.state oneWay w`
(the two-way run, or for `oneWay = true` the one-way run, whose leftmost cell receives no boundary
symbol), the only computation on $w$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
def MaxCommBounded (oneWay : Bool) (t f : ℕ → ℕ) : Prop :=
  M.HasTimeComplexity oneWay t ∧ ∀ w ∈ M.language oneWay, M.mcomm oneWay t w ≤ f w.length

/-- **Sum communication bounded automaton.** For $t, f : \mathbb{N} \to \mathbb{N}$, $M$ is sum
communication bounded by $f$, with time complexity $t$, if $M$ has time complexity $t$ and every
$w \in L(M)$, the language `M.language oneWay`, has $\mathrm{scomm}(w) \le f(|w|)$, the
communications being counted over the steps before $t(|w|)$ of the computation `M.state oneWay w`
(the two-way run, or for `oneWay = true` the one-way run, whose leftmost cell receives no boundary
symbol), the only computation on $w$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
def SumCommBounded (oneWay : Bool) (t f : ℕ → ℕ) : Prop :=
  M.HasTimeComplexity oneWay t ∧ ∀ w ∈ M.language oneWay, M.scomm oneWay t w ≤ f w.length

/-- **The class $\mathrm{MC}(f)$-OCA.** For $t, f : \mathbb{N} \to \mathbb{N}$, $M$ belongs to
$\mathrm{MC}(f)$-OCA with time complexity $t$ if $b_r$ is constantly $\bot$ and $M$, run as a
one-way automaton (`oneWay = true`), is max communication bounded, with time complexity $t$, by
some $g : \mathbb{N} \to \mathbb{N}$ with $g \in O(f)$: $g(n) \le C f(n)$ for a constant $C$ and
every large enough $n$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
def IsMCOCA (t f : ℕ → ℕ) : Prop :=
  M.IsOneWay ∧ ∃ g : ℕ → ℕ, (fun n => (g n : ℝ)) =O[atTop] (fun n => (f n : ℝ)) ∧
    M.MaxCommBounded true t g

/-- **The class $\mathrm{SC}(f)$-OCA.** For $t, f : \mathbb{N} \to \mathbb{N}$, $M$ belongs to
$\mathrm{SC}(f)$-OCA with time complexity $t$ if $b_r$ is constantly $\bot$ and $M$, run as a
one-way automaton (`oneWay = true`), is sum communication bounded, with time complexity $t$, by
some $g : \mathbb{N} \to \mathbb{N}$ with $g \in O(f)$: $g(n) \le C f(n)$ for a constant $C$ and
every large enough $n$.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (communication bounds). -/
def IsSCOCA (t f : ℕ → ℕ) : Prop :=
  M.IsOneWay ∧ ∃ g : ℕ → ℕ, (fun n => (g n : ℝ)) =O[atTop] (fun n => (f n : ℝ)) ∧
    M.SumCommBounded true t g

end CellularAcceptor

end Cslib.Computability
