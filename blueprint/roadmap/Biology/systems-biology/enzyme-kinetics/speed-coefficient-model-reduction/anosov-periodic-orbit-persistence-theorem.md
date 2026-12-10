# Anosov periodic-orbit persistence theorem

This page is about an autonomous Tikhonov (slow–fast) system whose reduced system has a periodic solution. It asks whether, for small $\varepsilon$, the full system keeps periodic solutions near that cycle, and how their periods relate to the period of the reduced cycle.

**Setting.** A **Tikhonov system** with small parameter $\varepsilon > 0$ has slow variables $x$ and fast
variables $z$, which depend on the time $t$:

$$\frac{dx}{dt} = f(x, z), \qquad \varepsilon \frac{dz}{dt} = g(x, z),$$

where $f$ and $g$ do not depend on $t$. Its formal limit $\varepsilon \to 0$ is the **reduced (slow) system**
$\dfrac{dx}{dt} = f(x, z)$, $z = \phi(x)$, where $\phi(x)$ solves $g(x, z) = 0$. The
**attached (fast) system** is $\dfrac{dz}{ds} = g(x, z)$, in a time variable $s$, with $x$ frozen as a parameter. Let $T > 0$, and let $x_0$ and $z_0$ be initial values of $x$ and $z$. Let $(X(t;\varepsilon), Z(t;\varepsilon))$, $t \in [0, T]$, solve the full system from
$(x_0, z_0)$, and let $\bar X(t)$ solve the reduced system from $x_0$. A **periodic solution of period $P_0$** of the reduced system is a solution $\tilde X(t)$ with $\tilde X(t + P_0) \equiv \tilde X(t)$. Its **orbit lifted to $z = \phi(x)$** is the set of points $(\tilde X(t), \phi(\tilde X(t)))$.

**Theorem.** Assume the right-hand sides are smooth enough for existence and
uniqueness. Suppose that along the trajectory $\bar X(t)$, $t \in [0,T]$, the root $z = \phi(\bar X(t))$ is an isolated, Lyapunov stable and
asymptotically stable equilibrium of the attached system, and that $z_0$ lies in the basin of
attraction of $\phi(x_0)$. If in addition the reduced system has a periodic solution $\tilde X(t)$ of
period $P_0$ that is stable in the linear approximation, then for small $\varepsilon$ the full system
has a family of periodic solutions with periods $P(\varepsilon) \to P_0$, whose orbits lie in a small
neighbourhood of the reduced orbit lifted to $z = \phi(x)$. The orbits and periods depend smoothly on
$\varepsilon$.

## Expansion

Anosov's result upgrades closeness on finite intervals to persistence of hyperbolic limit cycles, which is what
justifies reducing oscillatory signalling models such as NF-κB while keeping the oscillation period.

## Sources

- S. West, L. J. Bridge, M. R. H. White, P. Paszek, V. N. Biktashev, "A method of 'speed coefficients' for biochemical model reduction applied to the NF-κB system", Journal of Mathematical Biology (2015), <https://doi.org/10.1007/s00285-014-0775-x> (PMC4311267). Section 2.1, Theorem 2 (a special case of Anosov 1960, Theorem 5).
