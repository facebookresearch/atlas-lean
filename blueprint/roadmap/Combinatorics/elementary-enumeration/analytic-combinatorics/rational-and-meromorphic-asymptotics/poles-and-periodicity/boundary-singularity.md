# A singularity on the circle of convergence

Let $F$ be the holomorphic sum of $\sum_{n\ge 0}a_nz^n$ in its disc of convergence, and suppose the radius $r$ satisfies $0<r<\infty$. Then $F$ has at least one dominant singularity on $|z|=r$.



## Expansion

Separate the gluing step from the radius contradiction. Shrink the continuations to discs centred at boundary points. If discs with distinct centres intersect, their intersection meets the interior of the original disc along the chord between the centres. The intersection is connected, so the identity theorem gives agreement there. The glued domain contains the compact closed disc and hence a strictly larger concentric disc. The Cauchy coefficients on an intermediate circle give the same Taylor coefficients at $0$ with a strictly larger convergence radius. Attach a Mathlib-credited prerequisite for the analytic-domain identity principle [`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L224), specialized to the preconnected overlap; the result does not need the general manifold statement.

## Depends on

- [Dominant singularities of a Taylor series](dominant-singularity.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.1, immediate continuation and its uniqueness, p. 239; Theorem IV.5 and its proof, p. 240; §IV.2.2, Theorem IV.4, p. 237](https://ac.cs.princeton.edu/home/AC.pdf).
