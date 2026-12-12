# Laplace tidal equations and the Hough spectrum

The free oscillations of a thin ocean of uniform depth on a rotating sphere reduce to a one-parameter family of latitudinal eigenvalue problems whose eigenfunctions, the Hough functions, split into gravity, planetary, Kelvin and mixed Rossby–gravity branches controlled by Lamb's parameter.

## Statement

Let a sphere of radius $a$ rotate with angular velocity $\Omega>0$ and carry a layer of uniform resting depth $H>0$ under gravity $g>0$. With longitude $\lambda$, latitude $\varphi$ and $\mu=\sin\varphi$, Laplace's tidal equations for the eastward velocity $u$, northward velocity $v$ and surface displacement $\eta$ are

$$
\begin{aligned}
\partial_t u-2\Omega\sin\varphi\,v&=-\frac{g}{a\cos\varphi}\,\partial_\lambda\eta,\\
\partial_t v+2\Omega\sin\varphi\,u&=-\frac{g}{a}\,\partial_\varphi\eta,\\
\partial_t\eta+\frac{H}{a\cos\varphi}\left[\partial_\lambda u+\partial_\varphi(v\cos\varphi)\right]&=0.
\end{aligned}
$$

Define Lamb's parameter $\epsilon=4\Omega^2a^2/(gH)$. A normal mode is a nontrivial smooth solution of the form $(u,v,\eta)=\operatorname{Re}\{(U(\mu),V(\mu),Z(\mu))\,e^{i(s\lambda-\sigma t)}\}$ with $s\in\mathbb{Z}$ and real $\sigma\neq 0$; write $\nu=\sigma/(2\Omega)$.

(i) Reduction. $(U,V,Z)$ is a normal mode if and only if $Z$ is a nontrivial function, bounded at $\mu=\pm1$, such that $U$ and $V$ determined from $Z$ by the two momentum equations are smooth, and on every interval avoiding $\mu^2=\nu^2$ the function $Z$ satisfies Laplace's tidal equation

$$
\frac{d}{d\mu}\left(\frac{1-\mu^2}{\nu^2-\mu^2}\frac{dZ}{d\mu}\right)-\frac{1}{\nu^2-\mu^2}\left(-\frac{s}{\nu}\,\frac{\nu^2+\mu^2}{\nu^2-\mu^2}+\frac{s^2}{1-\mu^2}\right)Z+\epsilon Z=0.
$$

The solutions $Z$ are the Hough functions; each is either even or odd in $\mu$.

(ii) Weak-rotation limit. As $\epsilon\to 0$ the eigenfrequencies for fixed $s$ separate into gravity modes with $\nu^2\epsilon\to n(n+1)$, i.e. $\sigma^2\to gHn(n+1)/a^2$, and, for $s\neq 0$, rotational modes with $\nu\to -s/[n(n+1)]$, the Rossby–Haurwitz frequencies, where $n\ge |s|$; in both cases the Hough functions tend to the associated Legendre functions $P_n^{s}(\mu)$. The first-order rotational shift of a gravity mode is $\sigma=\pm\sqrt{gHn(n+1)}/a-\Omega s/[n(n+1)]+o(1)$.

(iii) Spectral classification. For fixed $s\ge 1$ and $\epsilon>0$ the eigenfrequencies, followed continuously in $\epsilon$, form an eastward family and a westward family of inertio-gravity (first-class) modes with $|\nu|\to\infty$ along each family, a westward family of planetary (second-class, rotational) modes accumulating at $\nu=0$, an eastward Kelvin branch and a westward mixed Rossby–gravity (Yanai) branch.

(iv) Equatorial trapping. As $\epsilon\to\infty$ with $\hat k=s\,\epsilon^{-1/4}$ fixed, along the sequence $\epsilon=(s/\hat k)^4$ with integer $s\to\infty$, the scaled frequencies $\hat\omega=\nu\,\epsilon^{1/4}$ converge to the roots of Matsuno's equatorial dispersion relation

$$
\hat\omega^2-\hat k^2-\frac{\hat k}{\hat\omega}=2n+1,\qquad n=0,1,2,\dots,
$$

excluding, for $n=0$, the spurious root $\hat\omega=-\hat k$ (so the $n=0$ roots are those of $\hat\omega^2-\hat k\hat\omega-1=0$, the mixed Rossby–gravity branch), together with the Kelvin root $\hat\omega=\hat k$, and as functions of $y=\epsilon^{1/4}\mu$ the Hough functions converge to the corresponding equatorial $\beta$-plane modes built from Hermite functions; the latitudinal trapping scale is $\epsilon^{-1/4}a$, the equatorial deformation radius.

## Depends on

- [f-plane and beta-plane shallow water equations](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)
- [Poincaré inertia–gravity wave dispersion](../rotating-shallow-water-waves/poincare-inertia-gravity-wave-dispersion.md)
- [Equatorial beta-plane Kelvin and Matsuno waves](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)
- [Rossby–Haurwitz spherical wave theorem](rossby-haurwitz-spherical-waves.md)

## Proof depends on

- [Rossby–Haurwitz spherical wave theorem](rossby-haurwitz-spherical-waves.md)
- [Equatorial beta-plane Kelvin and Matsuno waves](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Sources

- P.-S. Laplace, Recherches sur plusieurs points du système du monde, Mémoires de l'Académie royale des sciences de Paris (1775–1776).
- S. S. Hough, On the application of harmonic analysis to the dynamical theory of the tides. Part I, Philosophical Transactions of the Royal Society of London A 189 (1897); Part II, Philosophical Transactions of the Royal Society of London A 191 (1898).
- M. S. Longuet-Higgins, The eigenfunctions of Laplace's tidal equations over a sphere, Philosophical Transactions of the Royal Society of London A 262 (1968).
- T. Matsuno, Quasi-geostrophic motions in the equatorial area, Journal of the Meteorological Society of Japan 44 (1966).
- S. Chapman and R. S. Lindzen, Atmospheric Tides, D. Reidel, 1970.
