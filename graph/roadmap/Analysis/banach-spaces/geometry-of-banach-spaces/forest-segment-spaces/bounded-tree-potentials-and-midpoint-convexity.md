# Midpoint convexity and a renorming obstruction for bounded tree potentials, as a statement

On the tree of finite words over $\mathbb N$, choose whether to include the empty root among the coefficient coordinates. An admissible real test $f$ vanishes at an excluded root and satisfies $|\sum_{v\preceq s}f(v)|\le1$ for every word $s$. Choose one quadratic budget: sums of squared coefficients are at most one over every finite set of siblings; or over every finite antichain and $f$ has finite support; or over every finite subset and $f$ is square-summable. Define the norm of a finitely supported vector $x$ as the supremum of $|\sum_vx(v)f(v)|$ over the admissible tests and complete in that norm.

This is the statement that, for each of the two choices about the root and each of the three budgets, the resulting real Banach space is separable and infinite-dimensional. For every $0<t<1$ its averaged modulus is at least $\sqrt{1+t^2/4}-1$. The modulus is the infimum over unit $x$, supremum over norm-closed finite-codimensional subspaces $F$, and infimum over $y\in F$ with $\|y\|\ge1$, of $(\|x+ty\|+\|x-ty\|)/2-1$. No isomorphic real normed space is AUC, where AUC asks positivity at every $t>0$ of the corresponding one-sided modulus with $\|y\|=1$ and $\|x+ty\|-1$ in place of the average.

Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov (2016, §5) asked "Are the properties AMUC and AUC isomorphically equivalent?" and gave "a partial positive answer to this question" for spaces with an unconditional basis. Baudier states in a preprint (September 2026) that the Kadets–Werner modification of the Bourgain–Rosenthal space is asymptotically midpoint uniformly convex, and that this and a new geometric observation "answer, in the negative, the question of Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov". The statement here has been claimed in an OpenAI preprint, "Midpoint convexity from bounded tree potentials and path costs" (27 September 2026).

## Depends on

- [Unit-direction asymptotic moduli of a norm](unit-direction-asymptotic-moduli.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.
- [Sign-change renorming bound for an unconditional Schauder basis](../schauder-bases/unconditional-basis-midpoint-to-auc-renorming.md) (Dilworth et al. 2016, Proposition 5.1).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BoundedTreePotentials.TreeCalculus.main_counterexample` in the challenge file [lean/ComparatorChallenges/BoundedTreePotentials.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreePotentials.lean#L339-L348), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreePotentials.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- S. J. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. P. Revalski and N. V. Zhivkov, *Lenses and asymptotic midpoint uniform convexity*, J. Math. Anal. Appl. 436 (2016), 810–821, <https://doi.org/10.1016/j.jmaa.2015.11.061>: Definition 2.2, §5 and Proposition 5.1; read in the authors' copy, <https://denka.web.illinois.edu/AMUC_els4.pdf>.
- F. P. Baudier, *The Kadets–Werner modification of Bourgain–Rosenthal space is asymptotically midpoint uniformly convex*, [arXiv:2609.21283](https://arxiv.org/abs/2609.21283) (2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Midpoint convexity from bounded tree potentials and path costs* (27 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Midpoint-convexity-from-bounded-tree-potentials-and-path-costs-September-27-2026/manuscript.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
