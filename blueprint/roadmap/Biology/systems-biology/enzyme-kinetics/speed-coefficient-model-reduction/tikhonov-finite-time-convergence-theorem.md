# Tikhonov finite-time convergence theorem

This page is about a Tikhonov (slow–fast) system with a small parameter $\varepsilon$. It asks whether, on a finite time interval, the solution of the full system approaches the solution of the reduced system that the quasi-steady-state approximation gives, as $\varepsilon \to 0$.

**Setting.** A **Tikhonov system** with small parameter $\varepsilon > 0$ has slow variables $x$ and fast
variables $z$, which depend on the time $t$:

$$\frac{dx}{dt} = f(x, z, t), \qquad \varepsilon \frac{dz}{dt} = g(x, z, t).$$

Its formal limit $\varepsilon \to 0$ is the **reduced (slow) system**
$\dfrac{dx}{dt} = f(x, z, t)$, $z = \phi(x, t)$, where $\phi(x,t)$ solves $g(x, z, t) = 0$. The
**attached (fast) system** is $\dfrac{dz}{ds} = g(x, z, t)$, in a time variable $s$, with $x, t$ frozen as parameters. Here $T > 0$ is the length of the time interval, and $x_0$ and $z_0$ are the initial values of $x$ and $z$ at $t = 0$.

**Theorem.** Assume the right-hand sides are smooth enough for existence and
uniqueness. Let $(X(t;\varepsilon), Z(t;\varepsilon))$, $t \in [0, T]$, solve the full system from
$(x_0, z_0)$, and let $\bar X(t)$ solve the reduced system from $x_0$. Suppose that along
$\{(\bar X(t), t) : t \in [0,T]\}$ the root $z = \phi(\bar X(t), t)$ is an isolated, Lyapunov stable and
asymptotically stable equilibrium of the attached system, and that $z_0$ lies in the basin of
attraction of $\phi(x_0, 0)$. Then for every $t \in (0, T]$,
$$\lim_{\varepsilon \to 0} X(t;\varepsilon) = \bar X(t), \qquad \lim_{\varepsilon \to 0} Z(t;\varepsilon) = \phi(\bar X(t), t).$$

## Expansion

The full trajectory consists of an initial layer of duration $O(\varepsilon)$, during which $x \approx
x_0$ and $z$ relaxes along the attached system in the fast time $s = t/\varepsilon$, followed by slow
motion on the surface $z = \phi(x,t)$. For fixed $t > 0$ the layer has expired once $\varepsilon$ is
small, which gives the pointwise limit. Uniformity as $t \to 0$ fails because of the layer.

## Sources

- S. West, L. J. Bridge, M. R. H. White, P. Paszek, V. N. Biktashev, "A method of 'speed coefficients' for biochemical model reduction applied to the NF-κB system", Journal of Mathematical Biology (2015), <https://doi.org/10.1007/s00285-014-0775-x> (PMC4311267). Section 2.1, Theorem 1 (a special case of Tikhonov 1952, Theorem 1).
