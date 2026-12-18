# Echebarria-Karma amplitude equation for spatially discordant alternans

Near alternans onset in a paced cable, the alternans amplitude obeys a Ginzburg-Landau-type equation with a nonlocal restitution term; for its linear stationary interior problem on the half-line, without a pacing-end condition, bounded solutions have nodes spaced $2\pi(\xi^2\Lambda)^{1/3}/\sqrt3$.

Let a one-dimensional cable $x\ge0$ be paced periodically at $x=0$ near the period-doubling threshold, with smooth restitution, and let $a(x,t)$ be the alternans amplitude.

**Theorem (Echebarria and Karma, 2002).** Under the hypotheses above a multiscale expansion gives, at leading order,

$$
\tau\,\partial_ta=\sigma a-g\,a^3+\xi^2\partial_x^2a-w\,\partial_xa-\frac1\Lambda\int_0^xa(x',t)\,dx'
$$

with $\tau,g,\xi,\Lambda>0$. For the linearization at $\sigma=w=0$, a $C^3$ function $A$ on $[0,\infty)$ is a stationary solution iff $\xi^2A'''=A/\Lambda$ and $A''(0)=0$; its bounded solutions are $A=\operatorname{Re}(ce^{qx})$ with $q=(\xi^2\Lambda)^{-1/3}e^{2\pi i/3}$ and $\operatorname{Re}(cq^2)=0$, and each nonzero one has zeros spaced exactly $2\pi(\xi^2\Lambda)^{1/3}/\sqrt3$. If in addition $A'(0)=0$ is imposed, then $A\equiv0$.

## Depends on

None.

## Proof depends on

- [Action-potential-duration restitution stability criterion](../monodomain-and-reentrant-conduction/action-potential-duration-restitution-stability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Amplitude equation for alternans in a paced cable with dispersion-induced advection and nonlocal restitution coupling, as derived in the source
2. Derived calculation: the linearized stationary interior equation on the half-line reduces to a third-order equation plus the condition obtained at x = 0
3. Bounded solutions of this interior problem, their node spacing, and the observation that an added zero-gradient pacing condition forces the trivial solution

## Sources

- [B. Echebarria and A. Karma, *Instability and spatiotemporal dynamics of alternans in paced cardiac tissue*, Phys. Rev. Lett. 88 (2002), 208101](https://doi.org/10.1103/PhysRevLett.88.208101)
