/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphTypeTwo
public import MathlibExt.NumberTheory.Digits.NegTwoCubeDvd
public import MathlibExt.NumberTheory.Digits.NineDvdExponent
public import MathlibExt.NumberTheory.Digits.PositiveTwoCubeDvd
public import MathlibExt.NumberTheory.Digits.ThreePowCubeBound
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeOneRelIso
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeRelIso
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues
public import MathlibExt.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdPathLengthToASubOne
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryTwoDigitsCompleteIff
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentRelIso
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeThreeCyclic

/-!
# Exact covering system digraphs of degree 2

Statements from Dana Neidmann, [*Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of
Integers*](https://math.colgate.edu/~integers/aa107/aa107.pdf),
INTEGERS 26 (2026), Article A107.
The theorem `ecsd_type_three_relIso` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeRelIso`, the
theorem `ecsd_two_neg_two_descendants` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants`, the
theorem `ecsd_neg_two_neg_two_cycles` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles`, the
theorem `ecsd_type_three_two_cyclic_iff` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff`, the
theorem `ecsd_path_length_to_a_sub_one` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdPathLengthToASubOne`, the
theorem `negabinary_digits_one_a_complete_iff` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff`, the
theorem `negabinary_two_digits_complete_iff` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryTwoDigitsCompleteIff`, the
theorem `ecsd_one_component_iff` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff`, the
theorem `ecsd_single_component_zero_cyclic_iff` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff`, the
theorem `ecsd_single_component_relIso` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentRelIso`, and the
theorem `ecsd_type_three_three_cyclic` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeThreeCyclic`.

For a representative set `S = {(aᵢ, dᵢ)}` of an exact covering system, the exact
covering system digraph (ECSD) `G_S` has vertex set `ℤ` and an edge `n → dᵢ n + aᵢ`
for each `n` and each `i`; the paper writes it `G(d₁n + a₁, …, d_r n + a_r)`. Here it is
the relation `ecsdAdj d a` with `d a : Fin r → ℤ`, so `G(d₁n + a₁, d₂n + a₂)` is
`ecsdAdj ![d₁, d₂] ![a₁, a₂]`.

Conventions used below, following Section 1 of the paper:
* a *cyclic vertex* `m` is a vertex on a cycle, stated as
  `Relation.TransGen (ecsdAdj d a) m m`;
* the ECSD *has a single component* when every two vertices are joined in the
  underlying undirected graph, stated as `∀ m n, Relation.EqvGen (ecsdAdj d a) m n`;
* a *`k`-descendant* of `m` is the end of a directed walk of exactly `k` edges from `m`
  (`IsKDescendant`);
* a cycle `(c₁, …, c_t)` is a list of distinct vertices with consecutive edges closing
  up (`IsDigraphCycle`);
* `ord(g, a)` is `orderOf (g : ZMod a)`.

The finite digit representation criterion is proved in
`MathlibExt.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cycles of the digraph $G(2n, 2n - a)$.** For an integer $b$ write $G_b$ for the digraph
$G(2n, 2n - b)$ on $\mathbb{Z}$, with an edge $m \to 2m$ and an edge $m \to 2m - b$ for every
integer $m$. Let $a$ be an odd natural number, write $x \bmod a$ for the residue of $x$ in
$\{0, \dots, a - 1\}$, and write $\operatorname{ord}(2, q)$ for the multiplicative order of $2$
modulo $q$. Then (i) $G_a$ has a loop at $m$ if and only if $m = 0$ or $m = a$; (ii) $G_a$ has a
directed walk of positive length from $m$ back to $m$ if and only if $0 \le m \le a$; (iii) the
list $(2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a)}$ is a cycle of $G_a$; for every integer
$b$ with $1 \le b < a$ the list $(b 2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a/\gcd(a, b))}$
is a cycle of $G_a$; and every cycle of $G_a$ with more than one vertex is a rotation of one of
these lists for some integer $b$ with $1 \le b < a$; (iv) for all natural numbers $t$ and $a'$
with $a = t a'$, a list $(c_1, \dots, c_s)$ of integers is a cycle of $G_{a'}$ if and only if
$(t c_1, \dots, t c_s)$ is a cycle of $G_a$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 6
(`integers-2026-A107-thm-6`). -/
theorem_wanted ecsd_two_two_sub_cycles (a : ℕ) (ha : Odd a) :
    (∀ m : ℤ, ecsdAdj ![2, 2] ![0, -(a : ℤ)] m m ↔ m = 0 ∨ m = a) ∧
    (∀ m : ℤ, Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m ↔ 0 ≤ m ∧ m ≤ a) ∧
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod a))).map fun k => (2 : ℤ) ^ k % a) ∧
    (∀ b : ℤ, 1 ≤ b → b < a → IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a)) ∧
    (∀ c : List ℤ, IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) c → 1 < c.length →
      ∃ b : ℤ, 1 ≤ b ∧ b < a ∧ c ~r
        (List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a) ∧
    ∀ a' t : ℕ, a = t * a' → ∀ c : List ℤ,
      (IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a' : ℤ)]) c ↔
        IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) (c.map ((t : ℤ) * ·)))

/-- **Descendants modulo the difference of offsets.** Let $a_1, a_2, x, y$ be integers and
$k \in \mathbb{N}$. If $y$ is a $k$-descendant of $x$ in $G(-2n + a_1, -2n + a_2)$, that is,
the end of a directed walk of exactly $k$ edges from $x$, then
$$y \equiv (-2)^k x + a_1 \cdot \frac{1 - (-2)^k}{3} \pmod{|a_1 - a_2|}.$$
The quotient is an integer because $3$ divides $1 - (-2)^k$.

The exact-covering condition on $a_1, a_2$ is not needed.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 8
(`integers-2026-A107-thm-8`). -/
theorem_wanted ecsd_neg_two_descendant_modEq (a₁ a₂ m n : ℤ) (k : ℕ)
    (h : IsKDescendant (ecsdAdj ![-2, -2] ![a₁, a₂]) k m n) :
    n ≡ (-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3) [ZMOD |a₁ - a₂|]

end

end MetaMathlibExt
