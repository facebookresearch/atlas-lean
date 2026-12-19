# Zimm Relaxation Spectrum with Preaveraged Hydrodynamic Interaction

For a continuous Gaussian chain with preaveraged Oseen hydrodynamic interaction in the nondraining limit, the Kirkwood diffusion coefficient is exactly $\frac{8}{3\sqrt{6\pi^3}}\frac{k_BT}{\eta_sb\sqrt N}$ and the Zimm mode relaxation times are proportional to $N^{3/2}$, behaving like $p^{-3/2}$ for large mode number $p$.

Let $N>0$ be the contour length in segments, $b>0$ the segment length, $\eta_s>0$ the solvent viscosity, $T>0$, and $k=3k_BT/b^2$. Averaging the Oseen tensor over the Gaussian equilibrium distribution of $R_n-R_m$ (with $\langle|R_n-R_m|^2\rangle=b^2|n-m|$) gives the preaveraged mobility kernel

$$
h(n,m)=\frac{1}{(6\pi^3)^{1/2}\,\eta_s\,b\,|n-m|^{1/2}}\qquad(n\ne m,\ n,m\in[0,N]),
$$

where the nondraining limit discards the local Stokes friction term. For integers $p,q\ge 0$ define

$$
h_{pq}=\frac{1}{N^2}\int_0^N\int_0^N\cos\frac{p\pi n}{N}\cos\frac{q\pi m}{N}\,h(n,m)\,dn\,dm,\qquad k_p=\frac{2\pi^2k\,p^2}{N},
$$

the Kirkwood diffusion coefficient $D_K=k_BT\,h_{00}$, and, in the mode-diagonal Zimm approximation, the relaxation times $\tau_p=1/(k_p\,h_{pp})$ for $p\ge 1$. Then:

1. All $h_{pq}$ are finite, and

    $$
    D_K=\frac{8}{3\sqrt{6\pi^3}}\,\frac{k_BT}{\eta_s\,b\,\sqrt{N}}\approx 0.196\,\frac{k_BT}{\eta_s\,b\,\sqrt{N}} .
    $$

2. For $p\ge 1$, $h_{pp}=I_p/\big((6\pi^3)^{1/2}\eta_sb\sqrt N\big)$ with $I_p=\int_0^1\int_0^1\cos(p\pi s)\cos(p\pi t)\,|s-t|^{-1/2}\,ds\,dt>0$ independent of $N$; hence

    $$
    \tau_p=\frac{(6\pi^3)^{1/2}}{6\pi^2\,p^2\,I_p}\,\frac{\eta_s\,b^3\,N^{3/2}}{k_BT}.
    $$

3. $\sqrt{p}\,I_p\to 1/\sqrt2$ as $p\to\infty$, so $\displaystyle\tau_p\sim\frac{\eta_s\,b^3\,N^{3/2}}{\sqrt{3\pi}\,k_BT\,p^{3/2}}$.

## Context

The Zimm model explains the dynamics of flexible polymers in dilute solution, where solvent-mediated hydrodynamic coupling makes the coil move like a sphere of radius proportional to $R_g$. Its laws $D\propto N^{-1/2}$ and $\tau_1\propto N^{3/2}$ replace the free-draining Rouse laws $D\propto N^{-1}$ and $\tau_1\propto N^2$ and match dilute-solution experiments under theta conditions.

## Depends on

None.

## Proof depends on

None.

## Expansion

The preaveraged kernel follows from $\langle 1/|r|\rangle=(6/(\pi b^2|n-m|))^{1/2}$ for a centered Gaussian vector with $\langle|r|^2\rangle=b^2|n-m|$ and the isotropic average of the Oseen tensor, which is $\frac{1}{6\pi\eta_s|r|}I$. Integrability of $|s-t|^{-1/2}$ on the unit square gives finiteness, and $\int_0^1\int_0^1|s-t|^{-1/2}\,ds\,dt=8/3$ gives $D_K$; the substitution $n=Ns$ gives the $N^{-1/2}$ factor in $h_{pp}$ exactly, and positivity of $I_p$ follows because $|u|^{-1/2}$ is a positive-definite kernel (its Fourier transform is positive). The mode stiffness $k_p$ comes from inserting $R_n=X_0+2\sum_{p\ge1}X_p\cos(p\pi n/N)$ into the continuous spring energy. Item 3 uses $\cos a\cos b=\frac12(\cos(a-b)+\cos(a+b))$ and the Fresnel-type integral $\int_0^\infty u^{-1/2}\cos(p\pi u)\,du=(2p)^{-1/2}$. Prerequisites: Gaussian moment of $1/|r|$, the Oseen tensor angular average, Fourier positivity of $|u|^{-1/2}$, and oscillatory-integral asymptotics.

## Sources

- B. H. Zimm, Dynamics of polymer molecules in dilute solution: viscoelasticity, flow birefringence and dielectric loss, J. Chem. Phys. 24 (1956) 269-278, [doi:10.1063/1.1742462](https://doi.org/10.1063/1.1742462)
