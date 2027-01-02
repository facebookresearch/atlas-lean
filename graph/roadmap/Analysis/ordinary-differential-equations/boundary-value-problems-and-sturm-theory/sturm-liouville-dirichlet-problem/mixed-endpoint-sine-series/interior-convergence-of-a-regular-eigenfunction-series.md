# Interior convergence of a regular Sturm–Liouville series

Consider the [regular separated problem](weighted-eigenfunction-coefficient.md) on $[a,b]$ with $a<b$, $p,p',q,r$ continuous, $p,r>0$, $q\ge0$ and the nonnegative boundary constants specified there. List one real eigenfunction $y_n$ for each eigenvalue in strictly increasing eigenvalue order, starting with $n=1$ and including zero if it is an eigenvalue.

Let $f:[a,b]\to\mathbb R$ be continuous and piecewise smooth. This means there is a finite partition on whose open pieces $f$ is continuously differentiable, with finite one-sided limits of its derivative at the ends of each piece. Set $c_n=C_r(f,y_n)$, the weighted coefficient with no normalization assumed for $y_n$.

For every $x$ with $a<x<b$,

$$
\lim_{N\to\infty}\sum_{n=1}^N c_n y_n(x)=f(x).
$$

The boundary conditions are imposed on the eigenfunctions, not on $f$. The assertion concerns interior points only.

## Depends on

- [Weighted coefficient of an eigenfunction](weighted-eigenfunction-coefficient.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Piecewise Continuous](../../../../../Biology/systems-biology/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): the finite partition and one-sided limits for the scalar derivative, with the interval translated to start at zero.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](../regular-sturm-liouville-spectral-theory/eigenfunction-basis.md): the series converges to $f$ in the weighted norm.

## Expansion

Lebl states Theorem 5.1.4 without proof. Attach a settling source that proves interior pointwise convergence for continuous piecewise smooth data, and split its steps into planned pages.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=279), sixth edition, version 6.12, §4.3.2, p. 211, for piecewise smoothness; §5.1.1, (5.2) and Theorem 5.1.1 with the regularity convention that follows, pp. 274–275; §5.1.4, (5.3)–(5.4) and Theorem 5.1.4, pp. 278–279, for interior convergence.
