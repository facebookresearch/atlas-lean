# Sharp Green-function bounds for the harmonic measure of an off-center circular hole

Fix $|a|<1$ in the complex plane and $0<\epsilon<1-|a|$. Remove the closed disk of radius $\epsilon$ about $a$ from the open unit disk to form $\Omega_\epsilon$. Write $H_\epsilon(z)$ for the harmonic measure of the inner circle at $z$: the harmonic function with boundary values one on the hole and zero on the unit circle. Put

$$
 G(z)=\log\left|\frac{1-\bar a z}{z-a}\right|,\qquad A=1-|a|^2,\qquad g_\pm=\log\frac{A\pm|a|\epsilon}{\epsilon}.
$$

The exact range bounds for the quotient throughout the open domain are

$$
 \inf_{z\in\Omega_\epsilon}\frac{H_\epsilon(z)}{G(z)}=\frac1{g_+},\qquad
 \sup_{z\in\Omega_\epsilon}\frac{H_\epsilon(z)}{G(z)}=\frac1{g_-}.
$$

In particular, for fixed $a$ and $\Lambda=\log(A/\epsilon)$, the first uniform relative error in approximating $H_\epsilon$ by $G/\Lambda$ satisfies

$$
 \lim_{\epsilon\downarrow0}\frac{\Lambda}{\epsilon}\sup_{z\in\Omega_\epsilon}
 \left|\frac{\Lambda H_\epsilon(z)}{G(z)}-1\right|=\frac{|a|}{1-|a|^2}.
$$

The bounds and the supremum include points arbitrarily close to either boundary. At $a=0$ the approximation is exact at every admissible radius.

## Depends on

- [Harmonic measure](is-harmonic-measure.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Boundary values of the Perron envelope at barrier points](boundary-values-of-the-perron-envelope.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)

## Expansion

A good expansion links:

- Existence and uniqueness of the harmonic measure $H_\epsilon$ of the inner circle of $\Omega_\epsilon$, via explicit logarithmic barriers at every point of both boundary circles (no page yet).
- The identity $|1-\bar az|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)$, so that $G$ is positive and harmonic on $\Omega_\epsilon$ and vanishes on the unit circle (no page yet).
- The range $[g_-,g_+]$ of $G$ on the inner circle $|z-a|=\epsilon$ (no page yet).
- [Subharmonic barrier at a boundary point](subharmonic-barrier-at-a-boundary-point.md)
- [Boundary values of the Perron envelope at barrier points](boundary-values-of-the-perron-envelope.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), printed p. 251, for the planar logarithm $-\ln|x-y|$, whose normalization $G$ follows at its pole $a$. The main result is derived here.
