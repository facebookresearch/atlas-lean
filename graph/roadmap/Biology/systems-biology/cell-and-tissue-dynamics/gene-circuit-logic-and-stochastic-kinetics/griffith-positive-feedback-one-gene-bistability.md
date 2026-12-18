# Griffith theorem: positive autoregulation of one gene produces bistability only with cooperative feedback

A gene whose protein activates its own transcription shows bistability only with cooperative activation: with linear activation every nonzero state tends to one positive steady state, while cooperative activation allows two stable states.

Let $m(t),p(t)\ge0$ be mRNA and protein levels with $m'=a\,p^{k}/(1+p^{k})-b\,m$ and $p'=c\,m-d\,p$, constants $a,b,c,d>0$ and integer Hill exponent $k\ge1$ (after rescaling $p$ by its half-activation constant). Let $A=ac/(bd)$; steady states are $(0,0)$ and the points with $p=A\,p^{k}/(1+p^{k})$, $m=dp/c$.

**Theorem (Griffith, 1968).** Under the hypotheses above, every solution in the closed quadrant converges to a steady state; for $k=1$ and $A>1$ there is exactly one positive steady state and it attracts every solution with $(m(0),p(0))\ne(0,0)$; for $k\ge2$ and $A>\gamma_k$ there are exactly three steady states, the origin and the larger positive one linearly stable and the middle one a saddle:

$$
k\ge2,\ A>\gamma_k\ \implies\ \#\{\text{steady states}\}=3,\qquad \gamma_k=\min_{p>0}\frac{1+p^{k}}{p^{k-1}} .
$$

The system is cooperative ($m'$ increases with $p$ and $p'$ with $m$), irreducible and bounded on the closed quadrant, so by the planar theory of cooperative systems, the time reversal of competitive ones, it has no nonconstant periodic orbit and every bounded solution converges to a steady state. For $k\ge2$ the stable manifold of the saddle separates the basins of the two stable states.

## Depends on

None.

## Proof depends on

- [Planar competitive systems: no nonconstant periodic solutions](../../../../Dynamics/low-dimensional-dynamics/planar-competitive-systems/eq-of-periodic-of-competitive.md)
- [Time reversal interchanges strict cooperation and strict competition](../../../../Dynamics/low-dimensional-dynamics/planar-competitive-systems/time-reversal-interchanges-the-strict-sign-conditions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-variable mRNA-protein model with Hill activation and its forward-invariant bounded region.
2. Steady-state equation and counting positive roots as functions of k and A.
3. Stability classification by trace and determinant, and the saddle separatrix.
4. Planar cooperative systems have no nonconstant periodic orbits; convergence of all solutions.

## Sources

- [J. S. Griffith, *Mathematics of cellular control processes II. Positive feedback to one gene*, Journal of Theoretical Biology 20(2) (1968), 209-216.](https://doi.org/10.1016/0022-5193(68)90190-2)
