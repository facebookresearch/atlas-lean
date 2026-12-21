# Physical and Sinai–Ruelle–Bowen measures

Let $f : M \to M$ be a $C^2$ diffeomorphism of a compact Riemannian manifold $M$ with Riemannian volume $m$. An $f$-invariant Borel probability measure $\mu$ is **physical** if its Birkhoff ergodic basin has positive volume $m(B(\mu)) > 0$, and **SRB** if it has a positive Lyapunov exponent $\mu$-a.e. and absolutely continuous conditionals on unstable leaves.

## Definition

Let $M$ be a compact smooth Riemannian manifold of dimension $d \ge 1$ with Riemannian volume $m$, and let $f : M \to M$ be a $C^2$ diffeomorphism.

1. The **ergodic basin** of an $f$-invariant Borel probability measure $\mu$ is

    $$
    B(\mu) = \left\{x \in M : \lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} \varphi(f^k x) = \int_M \varphi\, d\mu \text{ for all } \varphi \in C(M)\right\}.
    $$

    The measure $\mu$ is called a **physical measure** if $m(B(\mu)) > 0$.

2. An $f$-invariant Borel probability measure $\mu$ is called a **Sinai–Ruelle–Bowen (SRB) measure** if:
   - $\mu$-almost every point $x \in M$ has at least one strictly positive Lyapunov exponent under $Df$, so that Pesin's unstable manifolds $W^u(x)$ exist and have positive dimension $\mu$-a.e.; and
   - for every measurable partition $\xi$ subordinate to the unstable lamination $W^u$, the conditional measures $\{\mu_x^\xi\}$ of $\mu$ are absolutely continuous with respect to the induced Riemannian volume $m_{W^u(x)}$ on the unstable leaves for $\mu$-almost every $x$.

By Young (2002), if $\mu$ is an ergodic SRB measure with no zero Lyapunov exponents $\mu$-a.e., then $m(B(\mu)) > 0$, so $\mu$ is a physical measure.

## Depends on

- [Birkhoff averages converge almost everywhere to the Birkhoff limit](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-birkhoff-average-ae.md)
- [Which vectors grow at which rates?](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md)

## Proof depends on

None.

## Sources

- L.-S. Young, ["What are SRB measures, and which dynamical systems have them?"](https://doi.org/10.1023/A:1019762724717), *Journal of Statistical Physics* 108 (2002), 733–754, Section 1 (definitions of physical and SRB measures).
- J.-P. Eckmann and D. Ruelle, ["Ergodic theory of chaos and strange attractors"](https://doi.org/10.1103/RevModPhys.57.617), *Reviews of Modern Physics* 57 (1985), no. 3, 617–656, Section III.B.
