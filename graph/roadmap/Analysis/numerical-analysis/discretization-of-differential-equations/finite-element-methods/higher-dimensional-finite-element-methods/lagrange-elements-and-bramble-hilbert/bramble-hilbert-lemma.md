# Bramble–Hilbert lemma

Any bounded linear functional or continuous seminorm on $W^{k,p}(D)$ that vanishes on polynomials of degree at most $k - 1$ is controlled by the highest-order Sobolev seminorm $|u|_{W^{k,p}(D)}$.

Let $d \ge 1$, let $k \ge 1$ be an integer, let $1 \le p \le \infty$, and let $D \subset \mathbb{R}^d$ be a bounded open domain of diameter $h_D = \operatorname{diam}(D)$ that is star-shaped with respect to an open ball $B \subset D$ of radius $\rho_B$, with chunkiness parameter $\gamma = h_D / \rho_B$.

1. (**Scaled polynomial approximation form**) There exists a constant $C_1 = C_1(d, k, p, \gamma) > 0$ depending on $D$ only through its chunkiness parameter $\gamma$ such that for every $u \in W^{k,p}(D)$, the averaged Taylor polynomial $Q^k u \in \mathcal{P}_{k-1}(D)$ over $B$ satisfies

$$
|u - Q^k u|_{W^{j,p}(D)} \le C_1 \, h_D^{k - j} \, |u|_{W^{k,p}(D)} \qquad (0 \le j \le k),
$$

and consequently $\inf_{q \in \mathcal{P}_{k-1}(D)} \|u - q\|_{W^{k,p}(D)} \le C(d, k, p, \gamma, h_D) \, |u|_{W^{k,p}(D)}$.

2. (**Functional and seminorm form**) If $f : W^{k,p}(D) \to \mathbb{R}$ is a bounded linear functional or a continuous seminorm satisfying $f(q) = 0$ for all $q \in \mathcal{P}_{k-1}(D)$ and $|f(u)| \le M \|u\|_{W^{k,p}(D)}$, then

$$
|f(u)| \le C(d, k, p, \gamma, h_D) \, M \, |u|_{W^{k,p}(D)} \qquad \text{for all } u \in W^{k,p}(D).
$$

More generally, on any bounded connected Lipschitz domain $D$ (a finite union of star-shaped domains), the polynomial infimum and functional/seminorm estimates hold with a constant $C = C(d, k, p, D)$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Sobolev class `W^{k,p}(U)`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Sources

- [J. H. Bramble and S. R. Hilbert, Estimation of linear functionals on Sobolev spaces with application to Fourier transforms and spline interpolation, *SIAM J. Numer. Anal.* 7 (1970), 112–124](https://doi.org/10.1137/0707006), Theorem 2, pp. 115–116.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Lemma 4.3.8 (Bramble–Hilbert lemma), pp. 103–104.
