# Bregman risk of a constant prediction for a finite law

Let $S\subseteq\mathbb R^d$ be convex. Write $U=\operatorname{ri}(S)$ for its interior in its affine hull and suppose $U\ne\varnothing$. Let $\phi:S\to\mathbb R$ be strictly convex on $S$ and differentiable on $U$ relative to that hull. For $x\in S$ and $s\in U$, write the Bregman divergence with the prediction second:

$$
D_\phi(x,s)=\phi(x)-\phi(s)-\langle x-s,\nabla\phi(s)\rangle .
$$

The pairing is the derivative of $\phi$ at $s$ applied to the direction $x-s$.

Let $x_1,\ldots,x_n$ be the distinct possible observations in $S$, with $n\ge 1$, and let their probabilities $p_i\ge 0$ sum to one. The **Bregman risk** of predicting the same $s\in U$ for every observation is

$$
J_\phi(s)=\sum_{i=1}^n p_i D_\phi(x_i,s).
$$

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Fréchet differentiability at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)
- [Probability distributions on a finite set](../../../../../Probability/not-yet-classified/is-dist.md)
- [Expectation under a finite weight](../../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), §2, Definition 1 (p. 1708) for the domain and divergence; §3.1, equation (1) and the opening of the proof of Proposition 1 (p. 1710) for the finite risk.
- Mathlib, [`intrinsicInterior`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Intrinsic.lean#L60-L62), for the relative interior convention.
