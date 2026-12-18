# Baxter Wiener-Hopf Factorization of the Ornstein-Zernike Equation

If the direct correlation function of a homogeneous fluid vanishes beyond a finite range $R$ and $1-\rho\hat c(k)>0$ for all real $k$, then $1-\rho\hat c$ factorizes through a finitely supported function $Q$, and the Ornstein-Zernike equation reduces to two one-dimensional equations.

Let $\rho>0$, $R>0$, and let $c:[0,\infty)\to\mathbb{R}$ be bounded and measurable with $c(r)=0$ for $r>R$, viewed as a radial function on $\mathbb{R}^3$. Its Fourier transform is

$$
\hat c(k)=\frac{4\pi}{k}\int_0^R r\,c(r)\sin(kr)\,dr\quad(k\ne0),\qquad \hat c(0)=4\pi\int_0^R r^2c(r)\,dr .
$$

Assume $1-\rho\hat c(k)>0$ for every real $k$.

**Theorem.** (i) There is a real function $Q$ on $[0,\infty)$, continuous, absolutely continuous on $[0,R]$, and equal to $0$ for $r\ge R$, such that with

$$
\hat Q(k)=1-2\pi\rho\int_0^R e^{ikr}Q(r)\,dr\qquad(k\in\mathbb{C}),
$$

one has $1-\rho\hat c(k)=\hat Q(k)\hat Q(-k)$ for all real $k$, and the entire function $\hat Q$ has no zeros in the closed upper half-plane $\operatorname{Im}k\ge0$. (ii) This $Q$ satisfies, for almost every $0<r<R$,

$$
r\,c(r)=-Q'(r)+2\pi\rho\int_r^R Q'(t)\,Q(t-r)\,dt .
$$

(iii) The Ornstein-Zernike equation $h=c+\rho\,c*h$ has a unique radial solution $h\in L^1(\mathbb{R}^3)$, and it satisfies, for almost every $r>0$,

$$
r\,h(r)=-Q'(r)+2\pi\rho\int_0^R (r-t)\,h(|r-t|)\,Q(t)\,dt .
$$

## Context

The factorization turns a three-dimensional convolution equation into equations on the finite interval $[0,R]$, which is what makes the Percus-Yevick, sticky-sphere and mean-spherical closures exactly solvable. It is the standard analytic tool of liquid-state integral-equation theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $1-\rho\hat c(k)$ as an even entire function of exponential type $R$ that tends to $1$ along the real axis and is strictly positive there; its logarithm is integrable against the Poisson kernel, so a Wiener-Hopf (Paley-Wiener) factorization produces a factor analytic and zero-free in the upper half-plane with exponential type at most $R$. The Paley-Wiener theorem identifies that factor as $1$ minus the Fourier-Laplace transform of a function supported in $[0,R]$, and boundedness of $c$ forces the $O(1/k)$ terms to cancel, giving continuity of $Q$ with $Q(R)=0$. Equating coefficients after inverse transformation gives (ii); for (iii), the Wiener-Levy theorem shows $\hat c/(1-\rho\hat c)$ is the transform of an $L^1$ function, and multiplying the transformed equation by $\hat Q(k)$ and inverting gives the second equation. Prerequisites are the Paley-Wiener theorem for exponential type, a scalar Wiener-Hopf factorization theorem, and the Wiener-Levy inversion lemma for radial $L^1$ functions on $\mathbb{R}^3$.

## Sources

- [R. J. Baxter, Ornstein-Zernike relation for a disordered fluid, Aust. J. Phys. 21 (1968) 563-569](https://doi.org/10.1071/PH680563)
