# Smoluchowski Smoothing and Work-Function Facet Dependence

A neutral surface charge layer with outward dipole moment $P$ per unit area lowers the work function by exactly $eP/\varepsilon_0$; hence Smoluchowski smoothing at steps, which creates outward step dipoles, makes the work function of a vicinal surface decrease linearly in step density.

**Helmholtz relation.** Let $\bar\rho(z)$ be the laterally averaged charge density (in SI units) of a planar interface, with $z$ the outward normal, $\int_{\mathbb{R}}|z|\,|\bar\rho(z)|\,dz<\infty$ and $\int_{\mathbb{R}}\bar\rho(z)\,dz=0$. Let the laterally averaged potential satisfy $\varepsilon_0\bar\phi''=-\bar\rho$ with $\bar\phi'(z)\to0$ as $z\to\pm\infty$ (no external field). Then

$$
\bar\phi(+\infty)-\bar\phi(-\infty)=\frac{P}{\varepsilon_0},\qquad P=\int_{\mathbb{R}}z\,\bar\rho(z)\,dz,
$$

and $P$ does not depend on the choice of origin.

**Work function.** If the bulk and its Fermi level are unchanged relative to $\bar\phi(-\infty)$, then adding a neutral surface charge redistribution with dipole moment $\Delta P$ per unit area changes the work function by $\Delta W=-e\,\Delta P/\varepsilon_0$, where $e>0$ is the elementary charge.

**Steps.** Consider a vicinal surface whose terraces have the dipole layer of the flat facet, with step density $n_s>0$ (steps per unit length perpendicular to the steps), each step carrying a smoothing dipole of outward component $p_s>0$ per unit step length, independent of $n_s$. Then

$$
W(n_s)=W_0-\frac{e\,p_s}{\varepsilon_0}\,n_s,
$$

with $W_0$ the work function of the flat facet: the work function decreases strictly and linearly in step density.

## Context

Smoluchowski explained the facet anisotropy of metal work functions by two competing dipoles: electron spill-out beyond the ion cores raises the work function, while lateral smoothing of the electron density over a corrugated or stepped surface creates an opposing dipole that lowers it. Open and stepped faces therefore tend to have lower work functions than close-packed ones, which affects their adsorption and electron-transfer properties.

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrating Poisson's equation once with $\bar\phi'(-\infty)=0$ gives $\varepsilon_0\bar\phi'(z)=-\int_{-\infty}^z\bar\rho$, and integrating again by parts gives $\varepsilon_0[\bar\phi(+\infty)-\bar\phi(-\infty)]=\int z\bar\rho\,dz$, using neutrality for the vanishing boundary term and origin independence. The electron potential energy outside is $-e\bar\phi(+\infty)$, so with fixed bulk levels the work function shifts by $-e\Delta P/\varepsilon_0$. For steps, linear superposition of electrostatics and lateral averaging over a period containing many steps give a dipole moment per unit area $P_0+n_sp_s$. The prerequisites are the one-dimensional Poisson equation with decay conditions, the moment condition ensuring convergence, and the modeling hypothesis that step dipoles are additive and independent of step density, which holds for dilute, non-interacting steps.

## Sources

- [R. Smoluchowski, Anisotropy of the electronic work function of metals, Phys. Rev. 60 (1941) 661–674](https://doi.org/10.1103/PhysRev.60.661)
