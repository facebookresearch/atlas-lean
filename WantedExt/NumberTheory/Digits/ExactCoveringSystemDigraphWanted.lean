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
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoTwoSubCycles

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
theorem `ecsd_two_two_sub_cycles` is proved in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoTwoSubCycles`.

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



/-- **Cyclic vertices of $G(-2n + 1, -2n + a)$ and their residues when $a \equiv 2 \pmod 3$.** Let
$a$ be an even integer with $a \equiv 2 \pmod 3$, and call an integer $m$ cyclic if the digraph
$G(-2n + 1, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to -2x + 1$ and an edge $x \to -2x + a$
for every integer $x$, has a directed walk of positive length from $m$ back to $m$. Then: if
$a \ge 2$, every integer $m$ with $-(a - 1)/3 < m < 2a/3$ is cyclic; if $a \le -2$, every integer
$m$ with $-2(|a| + 1)/3 < m < (|a| + 3)/3$ is cyclic; every residue class modulo $|a - 1|$
contains a cyclic integer; and there are a least cyclic integer $\ell$ and a greatest cyclic
integer $h$ such that $\ell \equiv h \pmod{|a - 1|}$, the list $(\ell, h)$ is a cycle, and any
two distinct cyclic integers that are congruent modulo $|a - 1|$ are $\ell$ and $h$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 13
(`integers-2026-A107-thm-13`). -/
theorem_wanted ecsd_type_three_three_cyclic (a : ℤ) (ha : Even a) (ha3 : a % 3 = 2) :
    (∀ m : ℤ, ((2 ≤ a ∧ -(a - 1) < 3 * m ∧ 3 * m < 2 * a) ∨
        (a ≤ -2 ∧ -2 * (|a| + 1) < 3 * m ∧ 3 * m < |a| + 3)) →
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m) ∧
    (∀ c : ℤ, ∃ m : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ∧ m ≡ c [ZMOD |a - 1|]) ∧
    ∃ lo hi : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi ∧
      (∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m → lo ≤ m ∧ m ≤ hi) ∧
      lo ≡ hi [ZMOD |a - 1|] ∧
      IsDigraphCycle (ecsdAdj ![-2, -2] ![1, a]) [lo, hi] ∧
      ∀ m m' : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m →
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m' m' → m ≡ m' [ZMOD |a - 1|] →
        m ≠ m' → ({m, m'} : Set ℤ) = {lo, hi}

end

end MetaMathlibExt
