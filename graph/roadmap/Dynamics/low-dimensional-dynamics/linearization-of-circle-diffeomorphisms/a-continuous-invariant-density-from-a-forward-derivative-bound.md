# A continuous invariant density from a forward derivative bound

Write $\mathbb T=\mathbb R/\mathbb Z$ and $R_\alpha(x)=x+\alpha$ on $\mathbb T$. Let $f$ be
an orientation-preserving $C^1$ diffeomorphism of $\mathbb T$. Thus it has a strictly increasing
lift $F:\mathbb R\to\mathbb R$ with $F(x+1)=F(x)+1$ and with $F,F^{-1}$ continuously
differentiable. Suppose its rotation number, the class of $\lim_{n\to\infty}F^n(0)/n$ modulo
$\mathbb Z$, has an irrational representative $\alpha$.

Use derivatives of lifts to take derivatives on the circle. Suppose that

$$
M=\sup_{n\ge 0}\sup_{x\in\mathbb T}D(f^n)(x)<\infty,
$$

where $f^0$ is the identity. Then $f$ is topologically conjugate to $R_\alpha$, and

$$
M^{-1}\le D(f^n)(x)\le M\qquad(n\in\mathbb Z,\ x\in\mathbb T).
$$

In particular the logarithms of the derivatives of all iterates are uniformly bounded.
There is a strictly positive continuous density $\rho$ on $\mathbb T$ with

$$
\int_0^1\rho(t)\,dt=1,\qquad \rho(f(x))Df(x)=\rho(x).
$$

Using the periodic representative of $\rho$, the lift $H(x)=\int_0^x\rho(t)\,dt$ induces an
orientation-preserving $C^1$ diffeomorphism $h$ with $h\circ f=R_\alpha\circ h$.

## Depends on

- [Rotation number of a lift](has-rotation-number.md), taken modulo $\mathbb Z$ on the circle
- [The successive derivative criterion](../../../Analysis/calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md), at order one

## Proof depends on

- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Arzelà–Ascoli for sequences](../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md)
- [Mean-value estimate along a segment](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-estimate-from-gateaux-derivatives.md)
- [Fibres of the irrational rotation coordinate](../circle-homeomorphisms/irrational-rotation-fibres.md)
- [Infinite additive order detects density](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/dense-rotations-of-a-circle/infinite-additive-order-detects-density.md)
- [Minimality of an action](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/minimal-monoid-actions/every-orbit-is-dense.md)
- [Chain rule in one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Higher regularity of the inverse](../../../Analysis/calculus-in-normed-spaces/local-inversion/regularity-of-the-inverse.md)

## Expansion

Separate exclusion of wandering intervals from the derivative estimate for negative iterates.
For a minimal circle homeomorphism $T$, consider a continuous real function $u$ whose sums
$\sum_{j=0}^{n-1}u(T^j x)$ are uniformly bounded in $x,n$. The transfer equation is
$u=\psi-\psi\circ T$ with continuous $\psi$. For $u=\log Df$ the density has the form
$e^{\psi+c}$, with $c$ chosen to give integral one.

## Related topics

- [Positive circle velocities from sampled flow maps](../../../Analysis/control-theory/transfer-functions-and-feedback/sampled-data-systems/positive-circle-velocities-from-sampled-flow-maps.md)
  uses a derivative bound over all integer iterates, rather than just the forward ones, to
  characterize time-one maps of positive velocities.

## Sources

The density and conjugacy assertions are derived here. The following references give background.

- M. R. Herman, [*Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*](https://www.numdam.org/item/PMIHES_1979__49__5_0/),
  Publ. Math. IHÉS 49 (1979), Chapter II, 9 (not read; unverified), on topological conjugacy,
  Chapter IV, 1.2.4, p. 41 (not read; unverified), on the logarithmic bound, and Chapter IV,
  proof of Theorem 6.1.1, p. 49 (not read; unverified), on the normalized integral.
- Gottschalk and Hedlund, via Herman, Chapter IV, Proposition 4.1 (not read; unverified),
  on the continuous transfer equation.
