# Local consequence over standard Łukasiewicz Kripke models is decidable

Let $[0,1]_{\mathrm{Ł}}$ be the [standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md), and let $K_{\mathrm{Ł}}$ be the class of [safe](../modal-many-valued-logics/safe-kripke-model.md) $[0,1]_{\mathrm{Ł}}$-Kripke models. The set of pairs $(\Gamma, \varphi)$ of a finite set $\Gamma$ of [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md) and a formula $\varphi$ such that $\varphi$ follows locally from $\Gamma$ in $K_{\mathrm{Ł}}$, $\Gamma \vdash^l_{K_{\mathrm{Ł}}} \varphi$ in the notation of [local consequence](../modal-many-valued-logics/local-consequence.md), is decidable.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that pairs $(\Gamma, \varphi)$, with $\Gamma$ given as a finite list, are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula, of a finite list of formulas or of a pair is computable from the codes of its parts; and from a number one can compute whether it codes a pair, a list or a formula, which connective, modality or constant forms the formula, and the codes of its parts; a set of pairs is *decidable* when the set of their codes is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Corollary 4.5.** *The finitary companion of $\vdash_{K_{\mathrm{Ł}}}$ is decidable.*" (p. 16), where "$[0,1]_{\mathrm{Ł}}$, the ***standard MV algebra***, further lets $a \cdot b \coloneqq \max\{0, a + b - 1\}$ and $a \to b \coloneqq \min\{1, 1 - a + b\}$" (p. 4), after "In the algebras below, $\wedge$ and $\vee$ stand for usual lattice conjunction (min) and disjunction (max) in $[0,1]$" (pp. 3–4), and "we will let $\mathbb{K}_{\mathrm{Ł}}$, $\mathbb{K}_{\omega\mathrm{Ł}}$ and $\mathbb{K}_\Pi$ to denote respectively $\mathbb{K}_{[0,1]_{\mathrm{Ł}}}$, $\mathbb{K}_{\{MV_n \colon n \in \omega\}}$ and $\mathbb{K}_{[0,1]_\Pi}$." (p. 5).

The source's claims beyond the statement above. The source states: "First, arising as a consequence of some results from [21] and [5], we show the decidability of the local modal Łukasiewicz logic (as consequence relation), which interestingly provides us with an example of a decidable modal logic whose transitive expansion is undecidable (a phenomena of which, to the best of our knowledge, there were not known examples up to now)." (p. 3).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [The standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 1, p. 3, Section 2, pp. 3–5 (the standard MV algebra and the class $\mathbb{K}_{\mathrm{Ł}}$), and Section 4, pp. 13–16 (Lemmas 4.1, 4.2 and 4.4, Corollary 4.3 and Corollary 4.5).
