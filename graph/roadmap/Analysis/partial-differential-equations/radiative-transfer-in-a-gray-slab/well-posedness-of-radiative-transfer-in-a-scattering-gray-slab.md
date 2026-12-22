# Well-posedness of radiative transfer in a scattering gray slab

This node covers the plane-parallel radiative transfer equation with isotropic scattering. Let $\tau_0 > 0$, $\omega \in [0, 1)$, let
$I_b$ be bounded and measurable on $[0, \tau_0]$, and let the incoming intensities $I^-(\mu)$ for $\mu > 0$ at $\tau = 0$ and $I^+(\mu)$ for
$\mu < 0$ at $\tau = \tau_0$ be bounded and measurable. Then there is exactly one $I \in L^\infty([0, \tau_0] \times [-1, 1])$, up to
equality almost everywhere, such that for almost every $\mu \ne 0$ the function $\tau \mapsto I(\tau, \mu)$ is absolutely continuous and
satisfies, for almost every $\tau$,

$$\mu\,\frac{\partial I}{\partial\tau} + I = (1 - \omega)I_b(\tau) + \frac{\omega}{2}\int_{-1}^{1} I(\tau, \mu')\,d\mu',$$

with $I(0, \mu) = I^-(\mu)$ for almost every $\mu > 0$ and $I(\tau_0, \mu) = I^+(\mu)$ for almost every $\mu < 0$. The source iteration that solves the transport equation with the previous iterate in the scattering integral
converges to it in $L^\infty$, with error decreasing at least by the factor $\omega$ per step.

## Depends on

None.

## Proof depends on

- [Fixed point](../../fixed-point-theory/banach-contraction-principle/fixed-point.md)
- [Fixed points of maps contracting on a complete invariant set](../../fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Expansion

- Prove that if $f$ is a $K$-contraction on a complete extended metric space with $K < 1$ and $x$ has finite distance to $f(x)$, then $f$ admits a [fixed point](../../fixed-point-theory/banach-contraction-principle/fixed-point.md) $y$ to which the iterates $f^{[n]}(x)$ converge with $\operatorname{edist}(f^{[n]}(x), y) \le \operatorname{edist}(x, f(x))\, K^n / (1 - K)$ ([Fixed points of maps contracting on a complete invariant set](../../fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md), with $s$ the whole space).

A good expansion writes the solution of the transport equation with a given source along characteristics, shows that this map
followed by angular averaging has sup-norm at most one, and concludes by the Banach fixed-point theorem. Nongray media, anisotropic scattering
and coupling to the energy equation are separate nodes.

## Sources

- M. F. Modest, *Radiative Heat Transfer*, 3rd edition, Academic Press, 2013, for the radiative transfer equation in participating media.
