# Entire interpolation on the coordinate axes and the diagonal

Let $f,g,h:\mathbb C\to\mathbb C$ be entire functions prescribing values on the three complex lines parametrized by $t\mapsto(0,t)$, $t\mapsto(t,0)$ and $t\mapsto(t,t)$, respectively. Suppose each function and its first derivative vanish at $0$. Then there is a holomorphic function $F:\mathbb C^2\to\mathbb C$ with

$$F(0,t)=f(t),\qquad F(t,0)=g(t),\qquad F(t,t)=h(t)\qquad(t\in\mathbb C).$$

The given derivatives are taken in the line parameter $t$. These vanishing conditions are sufficient; they are not asserted to be necessary.

## Depends on

- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the three one-variable data are holomorphic on the entire parameter plane.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): the first derivative is computed at the common parameter value zero on each line.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the interpolating function is jointly complex differentiable in the two ambient variables.

## Proof depends on

- [The second-order divided difference of a holomorphic function is holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-dslope-dslope.md): put $d(t)=h(t)-g(t)-f(t)$. Since $d(0)=d^{\prime}(0)=0$, its second divided difference at zero is an entire function $k$ equal to $d(t)/t^2$ off zero, with $k(0)=d^{\prime\prime}(0)/2$. Thus $t^2k(t)=d(t)$ for every $t$. Start with $g(z)+f(w)$, which has the prescribed axis values. Add $zwk(z)$: it is entire in the two variables, vanishes on both axes, and on the diagonal adds exactly $d(t)$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=147), v4.5 (December 9, 2026), §4.5. The interpolation statement is posed as an exercise in Exercise 4.5.3, printed p. 147, after the discussion of restriction to complex affine subspaces on p. 146.
