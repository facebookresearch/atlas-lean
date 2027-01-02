# Reflexive forest dual with a midpoint modulus and no AUC norm, as a statement

Use the forest that is the disjoint union, for $h\ge1$, of trees of words over $\mathbb N$ of length at most $h$, ordered by prefix only within a fixed component. Complete its finitely supported real sequences in the supremum norm over finite disjoint families of finite order-convex chains, a family contributing $(\sum_i|\sum_{v\in S_i}a_v|^2)^{1/2}$. This is the statement that the full continuous real dual $X$ of that completion is infinite-dimensional, separable and canonically reflexive (onto its bidual by the evaluation map).

For every $t>0$ the averaged modulus $\inf_{\|x\|=1}\sup_F\inf_{y\in F,\|y\|=1}[(\|x+ty\|+\|x-ty\|)/2-1]$ is at least $\sqrt{1+t^2/12}-1$, with $F$ norm-closed finite codimensional. For every seminorm $N$ and $0<\alpha\le\beta$ with $\alpha\|x\|\le N(x)\le\beta\|x\|$, the one-sided modulus defined by replacing the norm by $N$ and the average by $N(x+ty)-1$ fails to be positive for all $t>0$.

Start a graph at a single edge, and for $k$ rounds replace each edge by countably many two-edge paths with distinct midpoint vertices. On the final graph use unweighted shortest-path distance $d_k$. If $f$ maps its vertices to $X$ and for some $s>0$ all pairs satisfy $s d_k(u,v)\le\|f(u)-f(v)\|\le C s d_k(u,v)$, then $\sqrt{1+k/12}\le C$.

Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov (2016, §5) asked "Are the properties AMUC and AUC isomorphically equivalent?" and gave "a partial positive answer to this question" for spaces with an unconditional basis. Baudier states in a preprint (September 2026) that the Kadets–Werner modification of the Bourgain–Rosenthal space is asymptotically midpoint uniformly convex, and that this and a new geometric observation "answer, in the negative, the question of Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov". The statement here has been claimed in an OpenAI preprint, "Asymptotic midpoint uniform convexity and unbounded diamond distortion in a reflexive tree space" (27 September 2026).

## Depends on

- [Unit-direction asymptotic moduli of a norm](unit-direction-asymptotic-moduli.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ForestSpace.main_theorem` in the challenge file [lean/ComparatorChallenges/ForestSpace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ForestSpace.lean#L453-L462), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ForestSpace.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- S. J. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. P. Revalski and N. V. Zhivkov, *Lenses and asymptotic midpoint uniform convexity*, J. Math. Anal. Appl. 436 (2016), 810–821, <https://doi.org/10.1016/j.jmaa.2015.11.061>: Definition 2.2, §5 and Proposition 5.1; read in the authors' copy, <https://denka.web.illinois.edu/AMUC_els4.pdf>.
- F. P. Baudier, *The Kadets–Werner modification of Bourgain–Rosenthal space is asymptotically midpoint uniformly convex*, [arXiv:2609.21283](https://arxiv.org/abs/2609.21283) (2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Asymptotic midpoint uniform convexity and unbounded diamond distortion in a reflexive tree space* (27 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotic-midpoint-uniform-convexity-and-unbounded-diamond-distortion-in-a-reflexive-tree-space-September-27-2026/manuscript.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
