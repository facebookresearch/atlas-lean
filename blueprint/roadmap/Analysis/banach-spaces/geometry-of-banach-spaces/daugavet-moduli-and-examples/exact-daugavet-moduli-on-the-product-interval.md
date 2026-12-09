# A product-interval space with exact asymptotic moduli and no AUC renorming, as a statement

This is the statement that there exists a subspace $E$ of real $L^1$ on the countable product of uniform $[0,1]$ such that all the closedness, infinite dimension, whole-unit-ball measure-cover, unit-slice and rank-one Daugavet conclusions in [the product-interval construction](kadets-werner-measure-precompact-daugavet-space.md) hold. On this same $E$, at every unit $x$ and every $t>0$, the averaged and one-sided cofinite moduli $H(x,t),D(x,t)$ of [the exact modulus formulas](exact-asymptotic-moduli-for-measure-precompact-daugavet-spaces.md) equal $\max(t/2,t-1)$ and $\max(0,t-2)$. The infima over unit $x$ retain these equalities for all $t>0$, and no equivalent norm is AUC.

Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov (2016, §5) asked "Are the properties AMUC and AUC isomorphically equivalent?" and gave "a partial positive answer to this question" for spaces with an unconditional basis. The averaged modulus here is at most the AMUC modulus of their Definition 2.2, so its positivity makes the space asymptotically midpoint uniformly convex in their sense, while the statement also excludes every AUC renorming (the comparison of moduli is derived here). A negative answer is claimed in preprints: Baudier (September 2026), and the OpenAI preprint "Exact asymptotic moduli in a Daugavet subspace of $L_1$" (27 September 2026), which claims the statement here.

## Depends on

- [Exact asymptotic moduli for measure-precompact Daugavet spaces](exact-asymptotic-moduli-for-measure-precompact-daugavet-spaces.md).
- [A measure-precompact Daugavet space on the product unit interval](kadets-werner-measure-precompact-daugavet-space.md)

## Proof depends on

- [A measure-precompact Daugavet space on the product unit interval](kadets-werner-measure-precompact-daugavet-space.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ExactModuli.exact_example` in the challenge file [lean/ComparatorChallenges/DaugavetModuli.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DaugavetModuli.lean#L91-L102), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DaugavetModuli.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- S. J. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. P. Revalski and N. V. Zhivkov, *Lenses and asymptotic midpoint uniform convexity*, J. Math. Anal. Appl. 436 (2016), 810–821, <https://doi.org/10.1016/j.jmaa.2015.11.061>: Definition 2.2, §5 and Proposition 5.1; read in the authors' copy, <https://denka.web.illinois.edu/AMUC_els4.pdf>.
- F. P. Baudier, *The Kadets–Werner modification of Bourgain–Rosenthal space is asymptotically midpoint uniformly convex*, [arXiv:2609.21283](https://arxiv.org/abs/2609.21283) (2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Exact asymptotic moduli in a Daugavet subspace of $L_1$* (27 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-asymptotic-moduli-in-a-Daugavet-subspace-of-L1-September-27-2026/manuscript.pdf). The source is a preprint; no published version is listed.
