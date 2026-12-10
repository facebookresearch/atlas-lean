/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Sofic Groups Conjecture: every discrete countable group is
sofic.
-/
module

public import Mathlib.Basic.Countable.Defs
public import WantedExt.GroupTheory.ExistenceOfNonsoficGroupsWanted
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.SoficGroupsWanted

/-! Soficity is the shared
`MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted.IsSofic`
predicate: every finite set admits, for every positive error, a finite
permutation model with approximately multiplicative and approximately
injective maps. -/

/-- **Soficity of every countable group.** The statement that every countable group `G` satisfies
`IsSofic G`. (Discreteness is automatic: no topology is imposed.) Stated as a proposition only. -/
def conjecture.{u} : Prop :=
  ∀ (G : Type u) (_ : Group G) (_ : Countable G),
    MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted.IsSofic G

/--
**Negation of the conjecture that every countable group is sofic, as a statement.** This is the
statement that there exists a countable group $G$ that is not sofic in the sense of `IsSofic`: there
are a finite set $F\subseteq G$ and a real $\varepsilon>0$ such that for no natural $k$ is there a
map $\varphi\colon G\to\mathrm{Sym}(\{0,\dots,k\})$ with $\varphi(1)$ at normalized Hamming distance
less than $\varepsilon$ from the identity, $\varphi(gh)$ at distance less than $\varepsilon$ from
$\varphi(g)\varphi(h)$ for all $g,h\in F$, and $\varphi(g)$, $\varphi(h)$ at distance more than
$1-\varepsilon$ for all distinct $g,h\in F$.

Whether every group is sofic is Problem 21.86 of the Kourovka Notebook, which attributes the
question to M. Gromov and B. Weiss (submitted by A. Lubotzky). Ceccherini-Silberstein, Coornaert and
Phung (2025, §1) write that "no example of a non-surjunctive group, not even of a non-sofic group,
has been found up to now". The unrefereed preprint OpenAI, "Ten Advances in Mathematics and
Theoretical Computer Science" (version of 6 August 2026), states in its Chapter 3, "Nonsofic groups
exist", Theorem 1.1 (p. 79): "The unit group $L_{\mathbb F_2}(1,2)^\times$ is not sofic." The
Kourovka Notebook (arXiv:1401.0300v49, 20 October 2026, p. 192) marks Problem 21.86 as solved, with
the comment "No, not every (AI solution by OpenAI: https://cdn.openai.com/pdf/ten-proofs-oai.pdf)",
and cites further examples in a 2026 preprint of G. Kun and A. Thom. The unrefereed preprints F.
Fournier-Facio, "A torsion-free non-sofic group", arXiv:2608.02025 (2026), G. Kun and A. Thom,
"Nonsofic wreath products of residually finite groups", arXiv:2608.06222 (2026), and H. Sandhu and
A. Thom, "An example of a non-sofic hyperbolic group", arXiv:2610.24836 (2026), claim further
non-sofic groups: a finitely presented torsion-free one (Theorem 1.3), generalized wreath products
and group doubles (abstract), and a torsion-free, two-dimensional, word-hyperbolic one (abstract).

Source: T. Ceccherini-Silberstein, M. Coornaert and X. K. Phung, First-order model theory and
Kaplansky's stable finiteness conjecture for surjunctive groups, Groups Geom. Dyn. 19(2) (2025),
495–503, §1, https://doi.org/10.4171/ggd/885; OpenAI, Ten Advances in Mathematics and Theoretical
Computer Science (preprint, version of 6 August 2026), Chapter 3, Nonsofic groups exist, Theorem
1.1, p. 79, https://cdn.openai.com/pdf/ten-proofs-oai.pdf; E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (20 October
2026), Problem 21.86, p. 192, https://arxiv.org/abs/1401.0300v49; F. Fournier-Facio, A torsion-free
non-sofic group, arXiv:2608.02025v2 (2026), https://arxiv.org/abs/2608.02025v2; G. Kun and A. Thom,
Nonsofic wreath products of residually finite groups, arXiv:2608.06222v3 (2026),
https://arxiv.org/abs/2608.06222v3; H. Sandhu and A. Thom, An example of a non-sofic hyperbolic
group, arXiv:2610.24836v1 (2026), https://arxiv.org/abs/2610.24836v1.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.SoficGroupsWanted
