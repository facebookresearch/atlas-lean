# Martingale differences give vanishing perturbations on bounded time intervals

Consider the recursion and interpolation with field $F$, steps $\gamma_i$ and
perturbations $U_i$ of the vanishing perturbation condition. On a probability
space with increasing sequence of sub-σ-fields $(\mathcal F_n)_{n\ge0}$,
suppose the steps are deterministic, each $U_i$ is $\mathcal F_i$-measurable
and $\mathbb E[U_{n+1}\mid\mathcal F_n]=0$ almost surely for every $n\ge0$.
Suppose some real $q\ge2$ satisfies

$$
\sup_{n\ge0}\mathbb E\|U_{n+1}\|^q<\infty,\qquad
\sum_{i\ge1}\gamma_i^{1+q/2}<\infty.
$$

Then almost surely, for every $T>0$, $\Delta(t,T)\to0$ as $t\to\infty$.

## Depends on

- [Affine interpolation and vanishing perturbations on bounded time intervals](affine-interpolation-and-window-perturbations.md)
- [Euclidean space $\mathbb{R}^n$](../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [First Borel–Cantelli lemma for outer measures](../../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Supply the discrete martingale maximal inequality in (13) and the weighted Hölder estimate (14) used for $q>2$.

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §4.1, (7) and (10), pp. 11-12; §4.2, Robbins-Monro condition and Proposition 4.2, pp. 14-16.
