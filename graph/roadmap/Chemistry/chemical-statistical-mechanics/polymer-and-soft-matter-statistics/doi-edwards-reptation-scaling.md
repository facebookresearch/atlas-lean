# de Gennes-Doi-Edwards Reptation Scaling

For an entangled chain that diffuses along its tube with the Rouse curvilinear coefficient, the surviving fraction of the original tube is $\psi(t)=\sum_{p\text{ odd}}\frac{8}{p^2\pi^2}e^{-p^2t/\tau_d}$ with disengagement time $\tau_d\propto N^3/N_e$, and the center-of-mass diffusion coefficient scales as $N^{-2}$.

Consider a linear chain of $N$ segments of length $b$ and friction $\zeta$ per segment, confined to a tube with entanglement segment number $N_e$, where $1\le N_e<N$. The tube is a random walk of step $a=b\sqrt{N_e}$ and contour length $L=Na/N_e$. The chain moves only along the tube (reptation): its curvilinear displacement $\xi(t)$ is a one-dimensional Brownian motion with $\langle\xi(t)^2\rangle=2D_ct$, where $D_c=k_BT/(N\zeta)$ is the Rouse center-of-mass diffusion coefficient. A point of the original tube at curvilinear position $s\in(0,L)$ is vacated as soon as a chain end passes it. Let $\psi(t)$ be the expected fraction of the original tube still occupied at time $t$, i.e. $\psi(t)=\frac1L\int_0^L\mathbb{P}\big(s+\xi(t')\in(0,L)\text{ for all }t'\le t\big)\,ds$ in the standard one-dimensional reduction. Then:

1. For all $t\ge 0$,

    $$
    \psi(t)=\sum_{p\ge1,\ p\text{ odd}}\frac{8}{p^2\pi^2}\exp\!\left(-\frac{p^2t}{\tau_d}\right),\qquad \tau_d=\frac{L^2}{\pi^2D_c}=\frac{\zeta b^2}{\pi^2k_BT}\,\frac{N^3}{N_e},
    $$

    with $\psi(0)=1$.

2. Under the Doi-Edwards constitutive assumption that the stress relaxation modulus is $G(t)=G_N\psi(t)$ with plateau modulus $G_N$, one has $G(t)=G_N\sum_{p\text{ odd}}\frac{8}{p^2\pi^2}e^{-p^2t/\tau_d}$ and the zero-shear viscosity is $\eta_0=\int_0^\infty G(t)\,dt=\frac{\pi^2}{12}G_N\tau_d\propto N^3$.

3. In the same model the long-time center-of-mass diffusion coefficient is

$$
D_G=\frac{D_c\,a}{3L}=\frac{k_BT\,N_e}{3\zeta N^2}\propto N^{-2}.
$$

## Context

Reptation theory, introduced by de Gennes and developed by Doi and Edwards, is the basic model of entangled polymer melts and concentrated solutions. It explains the plateau modulus, the $N^{-2}$ self-diffusion law, and the near-cubic growth of melt viscosity with chain length.

## Depends on

- [Rouse Normal-Mode Relaxation Spectrum](rouse-normal-mode-spectrum.md)

## Proof depends on

None.

## Expansion

Item 1 is the survival probability of one-dimensional Brownian motion in an interval with absorbing ends, averaged over a uniform starting point: the eigenfunction expansion of the heat equation with Dirichlet conditions has modes $\sin(p\pi s/L)$ with decay rates $D_cp^2\pi^2/L^2$, and the uniform average leaves only odd $p$ with weights $8/(p^2\pi^2)$, which sum to $1$. Item 2 follows by termwise integration using $\sum_{p\text{ odd}}p^{-4}=\pi^4/96$. Item 3 uses that a curvilinear displacement $\Delta s$ along a random-walk tube of step $a$ moves the center of mass by a mean-square amount $a\,\langle\Delta s^2\rangle/L$ at long times, so that $6D_Gt=2D_cat/L$. Prerequisites: the Dirichlet heat kernel on an interval, Fourier sine series of the constant function, termwise integration of exponentially convergent series, and a lemma on center-of-mass displacement for chains sliding along Gaussian tubes.

## Sources

- P.-G. de Gennes, Reptation of a polymer chain in the presence of fixed obstacles, J. Chem. Phys. 55 (1971) 572-579, [doi:10.1063/1.1675789](https://doi.org/10.1063/1.1675789)
- M. Doi and S. F. Edwards, Dynamics of concentrated polymer systems. Part 1, J. Chem. Soc. Faraday Trans. 2 74 (1978) 1789-1801, [doi:10.1039/F29787401789](https://doi.org/10.1039/F29787401789)
