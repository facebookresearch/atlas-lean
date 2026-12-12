/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Rewriting.BottomUpSemiThue
public import Mathlib.Computability.DFA

/-!
# Bottom-up semi-Thue systems: stated results

Results of Durand and Sénizergues on bottom-up semi-Thue systems, stated over the definitions of
`CSLibExt.Computability.Rewriting.BottomUpSemiThue` and registered as `theorem_wanted`s. As on
the page, a semi-Thue system is a finite set of rules over a finite alphabet. The preservation of
regularity assumes `Finite α`, as the page does; Lemma 3.22 needs no finiteness, so it is stated
over every alphabet, which implies the page's statement.

* `LeftBasic.isBUMinus_one_map_swap`: the inverse of every left-basic semi-Thue system is
  `BU⁻(1)`.
* `IsBottomUp.isRegular_ancestors`: for a bottom-up system, the ancestors of a regular language
  form a regular language.

The coincidence of `BU(k)` and `BU⁻(k)` and the page's example `ab → db → c` are proved in
`CSLibExt.Computability.Rewriting.BottomUpSemiThue`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Rewriting

/-- **Inverses of left-basic semi-Thue systems are $\mathrm{BU}^-(1)$.** Let $R$ be a list of rules
over an alphabet $\alpha$ that is left-basic: it satisfies Sénizergues' conditions C1 and C2
(for all rules $(u, v)$, $(u', v')$ of $R$ and all words $x, y$: $v = x u' y$ implies that $x$ and
$y$ are empty, and $x v = u' y$ implies that $y$ is empty or $|y| \ge |v|$). Then the inverse of
$R$, the list of the rules $(v, u)$ for the rules $(u, v)$ of $R$, is $\mathrm{BU}^-(1)$: any two
words related by its derivation relation are related by one of its $\mathrm{bu}^-(1)$-derivations.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Lemma 3.22 in Section 3 (bottom-up systems). -/
public theorem_wanted LeftBasic.isBUMinus_one_map_swap {α : Type*} {R : List (Rule α)}
    (hR : LeftBasic R) :
    IsBUMinus 1 (R.map Prod.swap)

/-- **Bottom-up semi-Thue systems preserve regularity under inverse rewriting.** Let $R$ be a list
of rules over a finite alphabet $\alpha$ that is bottom-up, that is, $\mathrm{BU}(k)$ for some
$k \ge 1$, and let $L$ be a regular language over $\alpha$. Then the set of ancestors of $L$,
$\{s \mid \exists t \in L,\ s \to_R^* t\}$, is a regular language.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 4 (preservation of recognizability), Theorem 4.2 and Corollary 4.20,
with Section 2 (words viewed as terms). -/
public theorem_wanted IsBottomUp.isRegular_ancestors {α : Type*} [Finite α]
    {R : List (Rule α)} (hR : IsBottomUp R) {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular {s | ∃ t ∈ L, Derives R s t}

end Cslib.Decidability.Rewriting
