# A Sobolev function unbounded on every open subset

In the open unit ball $B\subset\mathbb R^n$, fix $n\ge2$, $1\le p<n$, and $0<\alpha<(n-p)/p$. Choose a sequence $(q_i)_{i\ge1}$ dense in $B$, so every nonempty open subset of $B$ contains at least one $q_i$. Define a nonnegative extended-valued function by

$$
 u(x)=\sum_{i=1}^{\infty}2^{-i}|x-q_i|^{-\alpha},\qquad x\in B,
$$

At a pole the corresponding term is assigned $+\infty$. The displayed sum is finite Lebesgue-almost everywhere and represents a class in $W^{1,p}(B)$. For every nonempty open $V\subset B$ and finite $M>0$, the superlevel set $\{x\in V:u(x)>M\}$ has positive Lebesgue measure. Thus no representative is bounded on $V$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md): use the open-ball basis of the unit ball with its relative topology.
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): changing the values on the countable set of specified poles does not change the Sobolev class.

## Proof depends on

- [Uniform Sobolev bound for moving inverse-power poles](uniform-sobolev-bound-for-moving-inverse-power-poles.md): each summand before weighting has Sobolev norm bounded independently of its center.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the positive coefficients $2^{-i}$ have finite sum.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the geometric bound on tails makes the partial sums Cauchy in $W^{1,p}(B)$. Completeness gives a Sobolev limit, and convergence in the Sobolev norm implies convergence in $L^p(B)$.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): for each $N$, apply monotone convergence to the $p$th powers of the nonnegative finite sums of terms with indices $N<i\le M$ as $M\to\infty$. The $L^p$ norm of the pointwise tail is at most $C\sum_{i>N}2^{-i}$. Thus the series is finite almost everywhere and is the same $L^p$ limit.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, series on p. 7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10), [norm estimate and conclusion on dense singularities, p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11); [§1.4, Theorem 1.15, p. 11](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=14) (Sobolev completeness). Kinnunen states unboundedness on every open subset. The positive-volume level-set check and identification of the pointwise series with the norm limit are independent details.
