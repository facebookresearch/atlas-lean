/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Alternation-trading proofs

The proof system of alternation-trading proofs that SAT is not in $\mathrm{DTS}(n^c)$: lines, the
rules R0 (initial speedup), R1 (speedup) and R2 (slowdown), derivations and refutations.

A line is a bounded-quantifier notation
${}^{1}(\exists n^{a_1})^{b_2} (\forall n^{a_2})^{b_3} \cdots
{}^{b_k}(Q n^{a_k})^{b_{k+1}}\, \mathrm{DTS}(n^{a_{k+1}})$, where $\mathrm{DTS}(n^a)$ is the class
of languages decided in deterministic time $n^{a + o(1)}$ and space $n^{o(1)}$. In the source a
line stands for a class of languages and a rule for an inclusion between two such classes, but a
derivation only applies the rules to the notation. So a line is recorded here by its exponents,
the rules act on them, the hypothesis $\mathrm{SAT} \in \mathrm{DTS}(n^c)$ enters only through its
exponent $c$ in R2, and the classes that lines stand for play no part in the definitions.

## Main definitions

- `Cslib.Complexity.AlternationTrading.Line`: a line, recorded by its exponents.
- `Cslib.Complexity.AlternationTrading.Line.alternations`: its number of alternations.
- `Cslib.Complexity.AlternationTrading.Step`: one inference by R0, R1, R2 or a dual form.
- `Cslib.Complexity.AlternationTrading.IsDerivation`: derivations.
- `Cslib.Complexity.AlternationTrading.IsRefutation`: refutations, or alternation-trading proofs.

## References

- Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower bounds",
  *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0 to R2
  and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
  manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.AlternationTrading

/-- **Line of an alternation-trading proof.** A line with $k \ge 0$ quantifier blocks is the
expression

$$
{}^{1}(\exists n^{a_1})^{b_2} (\forall n^{a_2})^{b_3} \cdots {}^{b_k}(Q n^{a_k})^{b_{k+1}}\,
\mathrm{DTS}(n^{a_{k+1}})
$$

with real exponents $a_1, \dots, a_{k+1} \ge 0$ and $b_2, \dots, b_{k+1} \ge 0$. Its leading
superscript is $b_1 = 1$, and its quantifiers alternate starting with $\exists$: the $i$-th block
$(Q_i n^{a_i})^{b_{i+1}}$ has $Q_i = \exists$ for odd $i$ and $Q_i = \forall$ for even $i$, so the
innermost quantifier $Q = Q_k$ is $\forall$ for even $k$ and $\exists$ for odd $k$. For $k = 0$
the line is ${}^{1}\mathrm{DTS}(n^{a_1})$.

The leading superscript and the quantifiers depend only on $k$, so a line is given by its
exponents: the list $[(a_1, b_2), \dots, (a_k, b_{k+1})]$ of its blocks, outermost first, and its
final exponent $a_{k+1}$. A line is a notation: the class of languages it stands for in the source
plays no part in the definition.

Source: Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower
bounds", *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0
to R2 and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf). -/
structure Line where
  /-- The quantifier blocks, outermost first: for $1 \le i \le k$, the entry at index $i - 1$ is
  the pair $(a_i, b_{i+1})$ of the block $(Q_i n^{a_i})^{b_{i+1}}$. -/
  blocks : List (ℝ × ℝ)
  /-- The exponent $a_{k+1}$ of the final class $\mathrm{DTS}(n^{a_{k+1}})$. -/
  time : ℝ
  /-- Each block $(a_i, b_{i+1})$ has $a_i \ge 0$ and $b_{i+1} \ge 0$. -/
  blocks_nonneg : ∀ p ∈ blocks, 0 ≤ p.1 ∧ 0 ≤ p.2
  /-- The final exponent satisfies $a_{k+1} \ge 0$. -/
  time_nonneg : 0 ≤ time

/-- **Alternations of a line.** A line with $k$ quantifier blocks has $k$ alternations: the number
of alternations of a line is the length $k$ of its list of blocks.

Source: Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower
bounds", *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0
to R2 and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf). -/
def Line.alternations (L : Line) : ℕ :=
  L.blocks.length

/-- **Rules of alternation-trading proofs.** Let $c$ be a real number, the exponent of the
hypothesis $\mathrm{SAT} \in \mathrm{DTS}(n^c)$; the source fixes $c > 1$, and the rules are
defined here for every real $c$. A line $L'$ follows from a line $L$ by one step (`Step c L L'`)
when the inclusion $L \subseteq L'$ is an instance of one of the rules below. In them, $\cdots$ is
an arbitrary, possibly empty, prefix of quantifier blocks, the same on both sides, and $b_k$ is
the superscript in front of the innermost block: the second exponent of the block before it, or
the leading superscript $b_1 = 1$ when the prefix is empty.

* **R0, initial speedup:** ${}^{1}\mathrm{DTS}(n^a) \subseteq
  {}^{1}(\exists n^x)^{\max\{x, 1\}} (\forall n^0)^1\, \mathrm{DTS}(n^{a - x})$ for $0 < x \le a$.
* **R1, speedup:** $\cdots {}^{b_k}(\forall n^{a_k})^{b_{k+1}} \mathrm{DTS}(n^{a_{k+1}})
  \subseteq \cdots {}^{b_k}(\forall n^{\max\{x, a_k\}})^{\max\{x, b_{k+1}\}}
  (\exists n^0)^{b_{k+1}} \mathrm{DTS}(n^{a_{k+1} - x})$ for $0 < x \le a_{k+1}$.
* **R2, slowdown:** $\cdots {}^{b_k}(\forall n^{a_k})^{b_{k+1}} \mathrm{DTS}(n^{a_{k+1}})
  \subseteq \cdots {}^{b_k}\mathrm{DTS}(n^{\max\{c b_k, c a_k, c b_{k+1}, c a_{k+1}\}})$.
* The dual forms of R1 and R2, with $\exists$ and $\forall$ interchanged.

The quantifiers of a line depend only on its number $k$ of blocks, so R0 applies to the lines with
no block, R1 and R2 to those with an even $k \ge 2$, and their dual forms to those with an odd
$k$. Lines have nonnegative exponents, so a step by R2 or its dual exists only when its new final
exponent is nonnegative, as it always is for $c \ge 0$.

Source: Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower
bounds", *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0
to R2 and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf). -/
inductive Step (c : ℝ) (L L' : Line) : Prop
  /-- **R0, initial speedup.** The line $L = {}^{1}\mathrm{DTS}(n^a)$ has no block,
  $0 < x \le a$, and $L' = {}^{1}(\exists n^x)^{\max\{x, 1\}} (\forall n^0)^1\,
  \mathrm{DTS}(n^{a - x})$: its blocks are $(x, \max\{x, 1\})$ and $(0, 1)$, and its final
  exponent is $a - x$. -/
  | initialSpeedup (x : ℝ) (hx : 0 < x) (hxa : x ≤ L.time) (hL : L.blocks = [])
      (hL' : L'.blocks = [(x, max x 1), (0, 1)]) (ht : L'.time = L.time - x)
  /-- **R1, speedup, or its dual.** The blocks of $L$ are blocks $P$ followed by the innermost
  block $(a_k, b_{k+1}) = (a, b)$, the final exponent $a_{k+1}$ of $L$ satisfies
  $0 < x \le a_{k+1}$, and $L'$ has the blocks $P$ followed by
  $(\max\{x, a_k\}, \max\{x, b_{k+1}\})$ and $(0, b_{k+1})$, and the final exponent
  $a_{k+1} - x$. -/
  | speedup (P : List (ℝ × ℝ)) (a b x : ℝ) (hx : 0 < x) (hxa : x ≤ L.time)
      (hL : L.blocks = P ++ [(a, b)]) (hL' : L'.blocks = P ++ [(max x a, max x b), (0, b)])
      (ht : L'.time = L.time - x)
  /-- **R2, slowdown, or its dual.** The blocks of $L$ are blocks $P$ followed by the innermost
  block $(a_k, b_{k+1}) = (a, b)$, and $L'$ has the blocks $P$ and the final exponent
  $\max\{c b_k, c a_k, c b_{k+1}, c a_{k+1}\}$, where $a_{k+1}$ is the final exponent of $L$ and
  $b_k$ is the second exponent of the last block of $P$, or the leading superscript $b_1 = 1$ if
  $P$ is empty. -/
  | slowdown (P : List (ℝ × ℝ)) (a b : ℝ) (hL : L.blocks = P ++ [(a, b)]) (hL' : L'.blocks = P)
      (ht : L'.time =
        max (c * (P.map Prod.snd).getLastD 1) (max (c * a) (max (c * b) (c * L.time))))

/-- **Alternation-trading derivation.** For a real number $c$ (the source fixes $c > 1$; the
definition is stated for every real $c$), a list of lines $L_0, L_1, \dots, L_m$ is a derivation
when each line $L_j$ with $1 \le j \le m$ follows from $L_{j-1}$ by one step, a rule R0, R1 or R2
or a dual form of R1 or R2 for the exponent $c$, and only the first and last lines may have zero
quantifiers: every line $L_j$ with $0 < j < m$ has at least one quantifier block. The empty list
and every one-line list are derivations.

Source: Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower
bounds", *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0
to R2 and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf). -/
def IsDerivation (c : ℝ) (lines : List Line) : Prop :=
  lines.IsChain (Step c) ∧ ∀ L ∈ lines.tail.dropLast, L.blocks ≠ []

/-- **Refutation, or alternation-trading proof.** For a real number $c$ (the source fixes $c > 1$;
the definition is stated for every real $c$), a list of lines is a refutation when it is a
derivation for the exponent $c$ whose first line is ${}^{1}\mathrm{DTS}(n^a)$ and whose last line
is ${}^{1}\mathrm{DTS}(n^b)$, both with no quantifier block, with $b < a$.

Source: Sam Buss, Ryan Williams, "Limits on alternation-trading proofs for time-space lower
bounds", *Computational Complexity*, 2015, doi:10.1007/s00037-015-0104-9 (Section 2.1, rules R0
to R2 and Definition 2.1 of refutation and derivation; numbering of the authors' revised journal
manuscript, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/paper-journal.pdf). -/
def IsRefutation (c : ℝ) (lines : List Line) : Prop :=
  IsDerivation c lines ∧ ∃ L L' : Line, lines.head? = some L ∧ lines.getLast? = some L' ∧
    L.blocks = [] ∧ L'.blocks = [] ∧ L'.time < L.time

end Cslib.Complexity.AlternationTrading
