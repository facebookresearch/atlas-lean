# Four labeled sensors, exact clock aliases and the three-sensor obstruction

Use the [drifting circle heat model](a-sensor-plane-criterion-for-identifying-all-active-heat-modes.md) $u_t=\kappa u_{xx}-cu_x$ on the labeled circle of circumference $2\pi$, with unknown $\kappa>0$, $c\in\mathbb R$ and real $f\in L^2(dx/(2\pi))$. At a known period $\Delta>0$ observe only the exact temperatures at fixed, labeled positions at the times $k\Delta$, $k=1,2,\ldots$.

The four positions $\theta_j=j\alpha$ for $j=0,1,2,3$ and $\alpha/\pi$ irrational satisfy the sensor-plane condition: each $V_n$ has dimension two and distinct positive frequencies have planes intersecting only at zero.

For these positions, and for any design satisfying that condition, the compatible models are exactly as follows:

- A constant record gives the matching constant profile almost everywhere and leaves both parameters free.
- For a nonconstant profile the record determines $\kappa$ and $f$ up to almost-everywhere equality of profiles. Let $g$ be the greatest common divisor of all positive $n$ with $a_n\ne 0$, where $a_n$ is the $n$th Fourier coefficient of $f$. The compatible drifts are precisely

    $$
    c+\frac{2\pi}{g\Delta}\mathbb Z.
    $$

    Observing the same model at the same positions also with period $\Delta'>0$ such that $\Delta'/\Delta$ is irrational determines $c$ uniquely.

No list of at most three positions works uniformly. For every nonempty such list, even at $c=0$, two smooth real single-frequency profiles of different frequencies at different positive diffusivities give identical nonconstant records. An empty list gives no information.

## Depends on

- [Drifting circle heat, active modes and sensor planes](a-sensor-plane-criterion-for-identifying-all-active-heat-modes.md)

## Proof depends on

- [A sensor-plane criterion for identifying all active heat modes](a-sensor-plane-criterion-for-identifying-all-active-heat-modes.md)
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Equality of complex exponential values](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md)

## Expansion

Separate the four-position construction from the lower bound for arbitrary labeled lists. Treat the single-clock drift lattice for possibly infinite active sets before intersecting the two clock lattices.

## Sources

The four-position construction, the exact drift ambiguity, its removal with two clocks and the sharp sensor count are derived here.
