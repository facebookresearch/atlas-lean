# Stokes's theorem of physical geodesy and Stokes's integral formula

Heiskanen and Moritz (1967, Secs. 1-7, 2-7, 2-13, 2-16 and 2-17), crediting Stokes (1849), state that the external gravity potential of a rotating planet is determined by an equipotential bounding surface, the total mass and the angular velocity, and in spherical approximation the geoid undulation is the Stokes-kernel convolution of the gravity anomaly.

1. (Stokes's theorem.) Let $S$ be a closed Lipschitz surface bounding a bounded region $K$ that contains all the masses of a planet of mass $M\gt0$ rotating with angular velocity $\omega$ about the $z$-axis, and let $\Omega_e=\mathbb{R}^3\setminus\overline{K}$ be connected. Suppose $V$ is continuous on $\overline{\Omega_e}$, harmonic in $\Omega_e$, $V(\mathbf{x})=GM/|\mathbf{x}|+O(|\mathbf{x}|^{-2})$ as $|\mathbf{x}|\to\infty$, and $S$ is a level surface of $W=V+\tfrac{1}{2}\omega^2(x^2+y^2)$. Heiskanen and Moritz (1967, Sec. 1-7, p. 17, and Sec. 2-7, p. 64) state that then $V$ in $\Omega_e$ is uniquely determined by $S$, $GM$ and $\omega$, independently of the density distribution inside $K$.

2. (Stokes's formula.) Let $R\gt0$, let $\gamma=GM/R^2$, and let $\Delta{g}$ be a continuous function on the unit sphere $S^2$ whose spherical harmonic components of degrees $0$ and $1$ vanish. Heiskanen and Moritz (1967, Sec. 2-13, eqs. (2-144) and (2-148), pp. 84-86, Sec. 2-16, eqs. (2-163a), (2-163b) and (2-164), pp. 92-94, and Sec. 2-17, from p. 95) state that then there is a unique function $T$, harmonic in $|\mathbf{x}|\gt{R}$, continuous up to $|\mathbf{x}|=R$ with continuous radial derivative there, $T=O(|\mathbf{x}|^{-3})$ at infinity, satisfying the fundamental boundary condition

    $$
    -\frac{\partial T}{\partial r} - \frac{2}{R}T = \Delta g \quad \text{on } r = R,
    $$

    and it is given on $r=R$ by

    $$
    T(R\boldsymbol{\xi}) = \frac{R}{4\pi}\int_{S^2}S(\psi)\,\Delta g(\boldsymbol{\eta})\,d\sigma(\boldsymbol{\eta}), \qquad \cos\psi = \boldsymbol{\xi}\cdot\boldsymbol{\eta},
    $$

    with the Stokes function

    $$
    S(\psi) = \frac{1}{\sin(\psi/2)} - 6\sin\frac{\psi}{2} + 1 - 5\cos\psi - 3\cos\psi\,\ln\left(\sin\frac{\psi}{2} + \sin^2\frac{\psi}{2}\right) = \sum_{n=2}^\infty\frac{2n+1}{n-1}P_n(\cos\psi).
    $$

    With the geoid undulation given by Bruns's formula $N=T/\gamma$,

    $$
    N(\boldsymbol{\xi}) = \frac{R}{4\pi\gamma}\int_{S^2}S(\psi)\,\Delta g(\boldsymbol{\eta})\,d\sigma(\boldsymbol{\eta}).
    $$

## Expansion

Following Heiskanen and Moritz (1967, Secs. 1-7, 2-7, 2-13, 2-16 and 2-17), break this node into planned pages for:

- spherical harmonics on $S^2$, the Legendre polynomials $P_n$ and the addition theorem (statement prerequisites for item 2);
- uniqueness for the exterior Dirichlet problem on $\Omega_e$, and the capacitary potential of $\overline{K}$, harmonic in $\Omega_e$, equal to $1$ on $S$ and asymptotic to a positive multiple of $1/|\mathbf{x}|$, which together show that a harmonic difference constant on $S$ and $O(|\mathbf{x}|^{-2})$ at infinity vanishes (proof prerequisites for item 1);
- the expansion of a function harmonic in $|\mathbf{x}|\gt{R}$, continuous up to $|\mathbf{x}|=R$ and regular at infinity, in exterior solid spherical harmonics, from which the boundary condition gives $T_n=R\,\Delta{g}_n/(n-1)$ for the degree-$n$ components, $n\ge2$ (proof prerequisite for item 2);
- the closed form of $\sum_{n\ge2}\frac{2n+1}{n-1}P_n(\cos\psi)$, from the generating function of the Legendre polynomials (proof prerequisite for item 2).

## Depends on

None.

## Proof depends on

None.

## Sources

- G. G. Stokes, On the variation of gravity at the surface of the Earth, *Transactions of the Cambridge Philosophical Society* 8 (1849), credited through W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 2-16 ("Stokes' Formula"), eqs. (2-163a), (2-163b) and (2-164), pp. 92-94 (not read; unverified).
- W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 1-7, p. 17, and Sec. 2-7, p. 64 (Stokes's theorem), Sec. 2-13, eqs. (2-144) and (2-148), pp. 84-86 (Bruns's formula and the fundamental equation of physical geodesy), and Sec. 2-17, from p. 95 (expansion of Stokes's function) (not read; unverified).
