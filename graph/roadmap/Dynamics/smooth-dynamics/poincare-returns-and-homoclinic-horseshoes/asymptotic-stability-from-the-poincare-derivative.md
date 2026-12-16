# Asymptotic stability from the derivative of the Poincaré map

A periodic orbit is asymptotically stable when the linearization of its Poincaré map at the fixed point has all its eigenvalues strictly inside the unit circle.

Let $M\subseteq\mathbb R^n$ be open, let $f:M\to\mathbb R^n$ be $C^k$ with $k\ge1$, and let $x_0$ lie on a nonconstant periodic solution of minimal period $T>0$, with orbit $\gamma(x_0)$. Let $\Sigma\ni x_0$ be a $C^k$ hypersurface transversal to $f$, with Poincaré map $P_\Sigma(y)=\Phi(\tau(y),y)$ defined for $y\in\Sigma$ near $x_0$ and $\tau(x_0)=T$, as in [Orbital stability and the Poincaré map](orbital-stability-and-the-poincare-map.md). The map $P_\Sigma$ fixes $x_0$, and its derivative there is a linear map $DP_\Sigma(x_0)$ of the $(n-1)$-dimensional tangent space $T_{x_0}\Sigma$ to itself. If every eigenvalue $\mu$ of $DP_\Sigma(x_0)$ satisfies

$$
|\mu|<1,
$$

then the orbit $\gamma(x_0)$ is asymptotically stable.

## Depends on

- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Asymptotic stability of a periodic orbit](../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/linearized-stability-along-periodic-orbits/asymptotic-stability-of-a-periodic-orbit.md)
- [Orbital stability and the Poincaré map](orbital-stability-and-the-poincare-map.md)

## Proof depends on

- [Orbital stability and the Poincaré map](orbital-stability-and-the-poincare-map.md)
- [Attracting and repelling periodic points of $C^1$ maps](attracting-and-repelling-periodic-points-of-c1-maps.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=328), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.2, p. 317, Corollary 12.3, stated there as a consequence of Lemma 12.2 and Theorem 10.1 (§10.2, p. 283), whose contraction estimate on a ball, applied to $P_\Sigma$ in coordinates on $\Sigma$, gives both the stability and the attraction of the fixed point that Lemma 12.2 requires; the hitting time and the Poincaré map, §6.4, p. 197, Lemma 6.9 and (6.25).
