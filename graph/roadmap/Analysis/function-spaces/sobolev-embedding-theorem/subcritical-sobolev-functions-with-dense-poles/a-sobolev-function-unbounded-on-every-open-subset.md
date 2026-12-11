# A Sobolev function unbounded on every open subset

In the open unit ball $B\subset\mathbb R^n$, fix $n\ge2$, $1\le p<n$, and $0<\alpha<(n-p)/p$. Choose a sequence $(q_i)_{i\ge1}$ dense in $B$, so every nonempty open subset of $B$ contains at least one $q_i$. Define a nonnegative extended-valued function by

$$
 u(x)=\sum_{i=1}^{\infty}2^{-i}|x-q_i|^{-\alpha},\qquad x\in B,
$$

where a term at its pole has value $+\infty$. The sum represents an element of $W^{1,p}(B)$, but for every nonempty open $V\subseteq B$,

$$
 \operatorname*{ess\,sup}_{x\in V}u(x)=+\infty
$$

with respect to Lebesgue measure. The unboundedness is not confined to the countable set of pole values.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)

## Proof depends on

- [Uniform Sobolev bound for moving inverse-power poles](uniform-sobolev-bound-for-moving-inverse-power-poles.md): each summand before weighting has Sobolev norm bounded independently of its center.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the positive coefficients $2^{-i}$ have finite sum.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): by the triangle inequality the weighted partial sums are Cauchy in the Sobolev norm. On every open subset containing $q_i$, even the single positive summand with pole $q_i$ exceeds any given finite level on a smaller punctured ball.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, series on p. 7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10), [norm estimate and conclusion on dense singularities, p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11); [§1.4, Theorem 1.15, p. 11](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=14) (Sobolev completeness).
