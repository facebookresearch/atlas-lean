# Tian-Pearl: P(v | do(x)) for a single treatment is identifiable iff no bidirected path joins X to its children

The effect of a single treatment on all other observed variables is identifiable exactly when no bidirected path joins the treatment to any of its children, and then an explicit c-component formula gives it.

**Theorem (Tian–Pearl).** Let $G$ be an ADMG over observed variables $V$, each with a finite range of at least two values, with a strictly positive observational law $P(v)$, let $X\in V$ be a single variable, and let $S_X$ be the c-component of $G$ containing $X$, with Q-factor $Q[S_X]$. Then $P(v\setminus x\mid\mathrm{do}(x))$ is identifiable if and only if there is no bidirected path from $X$ to any child of $X$. In that case

$$
P(v\setminus x\mid\mathrm{do}(x))=\frac{P(v)}{Q[S_X]}\sum_{x'}Q[S_X]\big|_{X=x'},
$$

where $Q[S_X]=\prod_{\{i:V_i\in S_X\}}P(v_i\mid v^{(i-1)})$ for a topological order $V_1<\dots<V_n$ of the directed part, and the sum replaces the value of $X$ by $x'$ inside $Q[S_X]$. More generally $P(s\mid\mathrm{do}(x))$ for $S\subseteq V\setminus\{X\}$ is identifiable whenever $X$ has no child in its c-component within the ancestral graph of $S$.

## Expansion

The observed law factorizes over c-components, and only the factor $Q[S_X]$ involves the mechanism of $X$. If no child of $X$ is in $S_X$, $Q[S_X\setminus\{X\}]=\sum_xQ[S_X]$ is computable, which gives the formula. If a child lies in $S_X$, two models with a bidirected path to that child disagree on the effect. A good expansion adds pages for Q-factors, the computation of $Q[S_X\setminus\{X\}]$ by marginalization, and the non-identifiability construction.

## Depends on

- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [Latent projection](../latent-projection-and-c-components/latent-projection.md)
- [The truncated factorization](../../probabilistic-graphical-models/causal-bayesian-networks/joint-intervene.md)

## Proof depends on

- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [The truncated factorization](../../probabilistic-graphical-models/causal-bayesian-networks/joint-intervene.md)
- [Non-identifiability under latent confounding](../non-identifiability-of-causal-effects-under-late/exists-same-observed-law-ne-do-prob.md)

## Sources

- J. Tian, J. Pearl, *A general identification condition for causal effects*, Proceedings of AAAI 2002, pp. 567-573, 2002. Main theorems (Sections 3-4). [https://cdn.aaai.org/AAAI/2002/AAAI02-085.pdf](https://cdn.aaai.org/AAAI/2002/AAAI02-085.pdf)
