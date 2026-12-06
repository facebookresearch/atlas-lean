# Duistermaat–Heckman localization formula

The oscillatory integral of the exponential of a Hamiltonian torus moment map against the Liouville volume form localizes exactly to a finite sum over the isolated fixed points of the torus action.

Let $(M, \omega, T^k, \mu)$ be a compact symplectic $2n$-manifold ($n \ge 1$) with a Hamiltonian action of $T^k = \mathbb R^k / (2\pi \mathbb Z)^k$ whose moment map satisfies $\iota_{X_\xi}\omega = d\langle \mu, \xi \rangle$. Suppose the fixed-point set $M^{T^k}$ is finite (isolated fixed points). At each $p \in M^{T^k}$, a $T^k$-invariant $\omega$-compatible complex structure $J$ splits $T_p M \cong \bigoplus_{j=1}^n \mathbb C$ into complex lines on which $\exp(X) \in T^k$ acts by $e^{i \alpha_{p, j}(X)}$ with nonzero weights $\alpha_{p,1}, \dots, \alpha_{p,n} \in \mathfrak t^* \setminus \{0\}$.

Then for every $X \in \mathfrak t$ such that $\alpha_{p, j}(X) \neq 0$ for all $p \in M^{T^k}$ and all $j \in \{1, \dots, n\}$, the oscillatory integral equals its stationary-phase expansion exactly:

$$
\int_M e^{i\langle \mu, X \rangle}\,\frac{\omega^n}{n!} = (2\pi)^n \sum_{p \in M^{T^k}} \frac{e^{i\langle \mu(p), X \rangle}}{\prod_{j=1}^n \bigl(i\,\alpha_{p, j}(X)\bigr)}.
$$

## Depends on

- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Morse–Bott property of Hamiltonian torus moment components](morse-bott-property-of-torus-moment-components.md)
- [Duistermaat–Heckman cohomology variation and polynomiality theorem](duistermaat-heckman-measure-polynomiality.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-topology/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Proof depends on

- [Morse–Bott property of Hamiltonian torus moment components](morse-bott-property-of-torus-moment-components.md)
- [Duistermaat–Heckman cohomology variation and polynomiality theorem](duistermaat-heckman-measure-polynomiality.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-topology/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Expansion

Derived here, not stated in the sources: for the unit sphere $S^2$ with $\omega = d\theta \wedge dh$ and $S^1$-rotation moment map $\mu = h \in [-1, 1]$ (weights $+1$ at $h = 1$ and $-1$ at $h = -1$), both sides equal $4\pi (\sin t)/t$ for $t \neq 0$, approaching the area $4\pi$ as $t \to 0$. Under the opposite moment-map sign convention $\iota_{X_\xi}\omega = -d\langle \mu, \xi \rangle$, the denominator factor $i\,\alpha_{p,j}(X)$ is replaced by $-i\,\alpha_{p,j}(X)$.

## Sources

- J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form of the reduced phase space*, Invent. Math. 69 (1982), 259–268, §3, [doi:10.1007/BF01399506](https://doi.org/10.1007/BF01399506).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Duistermaat–Heckman exact stationary-phase formula).
- M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28, §3, [doi:10.1016/0040-9383(84)90021-1](https://doi.org/10.1016/0040-9383(84)90021-1).
- N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren Math. Wiss. 298, Springer, 1992, Chapter 7, [doi:10.1007/978-3-642-58088-8](https://doi.org/10.1007/978-3-642-58088-8).
