# Stokes's theorem of physical geodesy and Stokes's integral formula

The external gravity potential of a rotating planet is determined by an equipotential bounding surface, the total mass and the angular velocity, and in spherical approximation the geoid undulation is the Stokes-kernel convolution of the gravity anomaly.

1. (Stokes's theorem.) Let $S$ be a closed Lipschitz surface bounding a bounded region $K$ that contains all the masses of a planet of mass $M\gt0$ rotating with angular velocity $\omega$ about the $z$-axis, and let $\Omega_e=\mathbb{R}^3\setminus\overline{K}$ be connected. Suppose $V$ is continuous on $\overline{\Omega_e}$, harmonic in $\Omega_e$, $V(\mathbf{x})=GM/|\mathbf{x}|+O(|\mathbf{x}|^{-2})$ as $|\mathbf{x}|\to\infty$, and $S$ is a level surface of $W=V+\tfrac{1}{2}\omega^2(x^2+y^2)$. Then $V$ in $\Omega_e$ is uniquely determined by $S$, $GM$ and $\omega$, independently of the density distribution inside $K$.

2. (Stokes's formula.) Let $R\gt0$, let $\gamma=GM/R^2$, and let $\Delta{g}$ be a continuous function on the unit sphere $S^2$ whose spherical harmonic components of degrees $0$ and $1$ vanish. Then there is a unique function $T$, harmonic in $|\mathbf{x}|\gt{R}$, continuous up to $|\mathbf{x}|=R$ with continuous radial derivative there, $T=O(|\mathbf{x}|^{-3})$ at infinity, satisfying the fundamental boundary condition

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

By Bruns's formula the geoid undulation is $N=T/\gamma$, so

$$
N(\boldsymbol{\xi}) = \frac{R}{4\pi\gamma}\int_{S^2}S(\psi)\,\Delta g(\boldsymbol{\eta})\,d\sigma(\boldsymbol{\eta}).
$$

## Depends on

- [MacCullagh's gravitational quadrupole theorem](maccullagh-gravitational-quadrupole-theorem.md)
- [Clairaut's theorem of geodesy](../hydrostatic-planetary-figures-and-rotation/clairaut-theorem-of-geodesy.md)

## Proof depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Sources

- G. G. Stokes, On the variation of gravity at the surface of the Earth, *Transactions of the Cambridge Philosophical Society* 8 (1849), pp. 131-171, [DOI:10.1017/cbo9780511702259.010](https://doi.org/10.1017/cbo9780511702259.010).
- W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, pp. 491-492, [DOI:10.1007/bf02525647](https://doi.org/10.1007/bf02525647).
- B. Hofmann-Wellenhof and H. Moritz, *Physical Geodesy*, 2nd edition, Springer, Vienna, 2006.
