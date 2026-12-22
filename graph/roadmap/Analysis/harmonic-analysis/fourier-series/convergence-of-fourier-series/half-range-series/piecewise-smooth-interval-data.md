# Piecewise smooth real data on a finite interval

In the Fourier-series convention, a real function $f$ on $[a,b]$, $a<b$, is piecewise smooth if there is a finite subdivision $a=t_0<\cdots<t_k=b$ such that on each open piece $(t_{j-1},t_j)$ the function is continuously differentiable, and both $f$ and $f'$ have finite one-sided limits from inside that piece at each end. The assigned values of $f$ at the subdivision points need not agree with the adjacent limits. In particular, this convention allows jumps as well as corners.

## Depends on

- [Is Piecewise Continuous](../../../../../Biology/systems-biology/cells-and-tissues/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): after translating the interval and taking a single real component, this is the finite-partition, one-sided-limit condition that Lebl requires for the function and its piecewise derivative.

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): first-order continuous differentiability is required on the open pieces, not across their joins.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative here is in one real variable.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.3.2, pp. 210–211, one-sided limit notation and the definitions of piecewise continuous and piecewise smooth functions before Example 4.3.2.
