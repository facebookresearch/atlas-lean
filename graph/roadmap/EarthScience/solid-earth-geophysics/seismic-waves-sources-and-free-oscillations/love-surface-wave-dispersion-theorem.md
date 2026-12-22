# Love surface-wave existence and dispersion

A uniform elastic layer over a uniform half-space traps horizontally polarized shear waves exactly when the layer is slower, and the trapped Love modes obey an explicit dispersion relation with a known mode count.

Let $z\ge0$ be depth with a traction-free surface at $z=0$. A layer $0<z<H$ ($H>0$) has density $\rho_1>0$ and shear modulus $\mu_1>0$, and it is welded at $z=H$ to a half-space $z>H$ with $\rho_2,\mu_2>0$. Put $\beta_j=\sqrt{\mu_j/\rho_j}$. A Love wave is a nonzero SH displacement

$$u_y(x,z,t)=U(z)\,e^{i(kx-\omega t)},\qquad k>0,\ \omega>0,$$

with $u_x=u_z=0$, that solves $\rho\,\partial_t^2u_y=\partial_x(\mu\,\partial_xu_y)+\partial_z(\mu\,\partial_zu_y)$ in each region, with $\mu_1U'(0)=0$, $U$ and $\mu U'$ continuous at $z=H$, and $U(z)\to0$ as $z\to\infty$. Write $c=\omega/k$ for the phase speed.

1. (Existence) Love waves exist if and only if $\beta_1<\beta_2$, and every Love wave has $\beta_1<c<\beta_2$.

2. (Dispersion relation) With $\eta_1=\sqrt{\beta_1^{-2}-c^{-2}}$ and $\eta_2=\sqrt{c^{-2}-\beta_2^{-2}}$, the pair $(\omega,c)$ belongs to a Love wave if and only if

    $$\tan(\omega H\eta_1)=\frac{\mu_2\,\eta_2}{\mu_1\,\eta_1},$$

    in which case $U(z)=\cos(\omega\eta_1z)$ on $[0,H]$ and $U(z)=\cos(\omega\eta_1H)\,e^{-\omega\eta_2(z-H)}$ for $z>H$, up to a constant factor.

3. (Mode count) Let $\beta_1<\beta_2$ and $\eta_{\max}=\sqrt{\beta_1^{-2}-\beta_2^{-2}}$. For each $\omega>0$ the dispersion relation has exactly

    $$N(\omega)=\left\lceil\frac{\omega H\eta_{\max}}{\pi}\right\rceil$$

    roots $\beta_1<c_0(\omega)<c_1(\omega)<\dots<c_{N(\omega)-1}(\omega)<\beta_2$, where $c_n(\omega)$ is the unique root on the branch $n\pi<\omega H\eta_1<n\pi+\pi/2$. The fundamental mode exists at every frequency, and the $n$-th overtone exists exactly for $\omega>\omega_n=n\pi/(H\eta_{\max})$. Each $c_n$ tends to $\beta_2$ as $\omega\downarrow\omega_n$ and to $\beta_1$ as $\omega\to\infty$.

## Depends on

- [Squared S-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-s-wave-speed-sq.md)
- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Proof depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press (1911), Chapter XI, for items 1 and 2 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §7.1, pp. 249–261, for items 1 to 3 (not read; unverified).
