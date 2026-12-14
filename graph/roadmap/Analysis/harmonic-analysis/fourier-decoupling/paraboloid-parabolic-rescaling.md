# Parabolic rescaling of a paraboloid decoupling estimate

Let $n\ge 2$, $2\le p\le\infty$, and $0<\delta\le\sigma<1/2$. Use the [paraboloid frequency caps](paraboloid-frequency-caps.md) and the [decoupled norms](paraboloid-decoupled-lp-norm.md), and put $\rho=\delta/\sigma$.

Suppose a finite [decoupling constant](l2-decoupling-constant.md) $K_p(\rho)$ satisfies

$$
\|h\|_{L^p(\mathbb R^n)}
\le K_p(\rho)\|h\|_{p,\rho}
$$

for every $h$ with Fourier support in $\mathcal A_\rho$ and finite decoupled norm $\|h\|_{p,\rho}$.

There is a constant $C>0$, depending only on the fixed dimension, exponent and cap conventions, such that for every $f$ with Fourier support in $\mathcal A_\delta$, and every $\tau\in\mathcal P_\sigma$,

$$
\|f_\tau\|_{L^p(\mathbb R^n)}
\le
C K_p(\delta/\sigma)
\left(
\sum_{\substack{\theta\in\mathcal P_\delta\\
\theta\cap\tau\ne\varnothing}}
\|f_\theta\|_{L^p(\mathbb R^n)}^2
\right)^{1/2},
$$

whenever the norms on the right are finite. The constant $C$ is independent of $\delta,\sigma,f,\tau$ and the admissible constant $K_p(\rho)$.

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)
- [The decoupled $L^p$ norm for paraboloid frequency caps](paraboloid-decoupled-lp-norm.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- The affine Fourier change of variables, transformed $L^p$ norms and cap correspondence in Bourgain–Demeter, proof of Proposition 4.1.

## Expansion

Separate the affine Fourier change-of-variables identities and the cap correspondence in the proof of Proposition 4.1 into stated proof dependencies.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ decoupling conjecture*, Annals of Mathematics **182** (2015), 351–389, Section 4, Proposition 4.1 and its proof, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
