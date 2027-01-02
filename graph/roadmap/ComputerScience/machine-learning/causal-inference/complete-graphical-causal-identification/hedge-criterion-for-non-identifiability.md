# Hedge criterion: a hedge for the exact query blocks identification and ID fails only at hedges

A hedge for the exact interventional query in the full causal diagram makes the effect non-identifiable, and the ID algorithm fails on a query only after exhibiting a hedge for a query in its recursion, so its failure certifies non-identifiability.

**Theorem (hedges and the failure of ID).** Let $G$ be an ADMG over observed variables $V$ and consider discrete semi-Markovian models compatible with $G$ in which every variable has a finite range of at least two values, with positive observational laws. For $R\subseteq V$, an $R$-rooted c-forest is a subgraph $F$ of $G$ (a vertex set together with a subset of the edges of $G$ among them) whose bidirected edges connect all its vertices, whose directed edges form a forest in which every vertex has at most one child, and whose set of vertices without children in $F$ is $R$. For disjoint $X,Y\subseteq V$, a hedge for $P(y\mid\mathrm{do}(x))$ in $G$ is a pair of $R$-rooted c-forests $F'\subseteq F$ with $R\subseteq\operatorname{An}(Y)_{G_{\overline X}}$, the ancestors of $Y$ in the graph $G_{\overline X}$ obtained from $G$ by removing every edge with an arrowhead into $X$ (directed and bidirected), $F\cap X\neq\varnothing$ and $F'\cap X=\varnothing$. Then:

1. If $G$ contains a hedge for $P(y\mid\mathrm{do}(x))$, the effect is not identifiable in $G$.
2. If the ID algorithm fails on input $P(y\mid\mathrm{do}(x))$ and $G$, it does so at a recursive call that exhibits a hedge for a query $P(y'\mid\mathrm{do}(x'))$ in a subgraph of $G$ arising in the recursion, and $P(y\mid\mathrm{do}(x))$ is not identifiable in $G$.

Consequently the effect is identifiable if and only if ID succeeds.

## Expansion

For part 1, two models agreeing on the observational law but not on the effect are built by placing bit-valued variables with parity mechanisms on the two c-forests, so that intervening on $F\cap X$ changes the law of the roots in one model only. For part 2, each failing line of ID is shown to present such a pair of c-forests for the current recursive query, and the non-identifiability of that query propagates back up the recursion to the original one. A good expansion adds pages for c-forests as subgraphs, hedges for a query, the parity construction and the propagation of non-identifiability through the recursion.

## Depends on

- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [Non-identifiability under latent confounding](../non-identifiability-of-causal-effects-under-late/exists-same-observed-law-ne-do-prob.md)

## Proof depends on

- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [Non-identifiability under latent confounding](../non-identifiability-of-causal-effects-under-late/exists-same-observed-law-ne-do-prob.md)

## Sources

- I. Shpitser, J. Pearl, *Complete identification methods for the causal hierarchy*, Journal of Machine Learning Research 9:1941-1979, 2008. Definition 16 (hedge) and Theorems 17-18. [https://jmlr.org/papers/v9/shpitser08a.html](https://jmlr.org/papers/v9/shpitser08a.html)
- I. Shpitser, J. Pearl, *Identification of joint interventional distributions in recursive semi-Markovian causal models*, Proceedings of AAAI 2006, pp. 1219-1226, 2006. Sections 4-5 (c-forests, hedges, completeness of ID). [https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf](https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf)
