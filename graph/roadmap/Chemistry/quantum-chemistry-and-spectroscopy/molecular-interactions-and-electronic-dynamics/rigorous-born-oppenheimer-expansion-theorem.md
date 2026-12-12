# Klein–Martinez–Seiler–Wang Born–Oppenheimer expansion theorem

Near a nondegenerate minimum of an isolated electronic level, the low-lying eigenvalues of the molecular Hamiltonian with small nuclear-mass parameter $h$ are the harmonic-oscillator levels of the surface plus corrections, with complete asymptotic expansions in powers of $h^{1/2}$.

Let $\mathcal H_e$ be a complex Hilbert space (electronic states) and $\{H_e(x)\}_{x\in\mathbb R^n}$ a family of self-adjoint operators on $\mathcal H_e$, bounded below uniformly in $x$, where $x$ are nuclear coordinates. For $h>0$ (in mass-scaled nuclear coordinates $x_A=(M_A/M)^{1/2}R_A$, atomic units, with $h^2=m_e/(2M)$ for a reference nuclear mass $M$) consider on $L^2(\mathbb R^n;\mathcal H_e)$

$$H(h)=-h^2\Delta_x\otimes1+H_e(x).$$

Assume: (H1) the family is smooth in the sense that, locally in $x$, it is unitarily equivalent through $x$-dependent coordinate changes in the electronic variables to a family with common domain $\mathcal D$ that is $C^\infty$ from $\mathbb R^n$ to the bounded operators $\mathcal D\to\mathcal H_e$ (for Coulomb interactions this is achieved by Hunziker's distortion, which moves the nuclear singularities and leaves spectra unchanged); (H2) there is an open set $\Omega\ni x_0$ and $g>0$ such that, for $x\in\Omega$, $\lambda(x)=\inf\sigma(H_e(x))$ is a simple eigenvalue and $\sigma(H_e(x))\setminus\{\lambda(x)\}\subset[\lambda(x)+g,\infty)$; (H3) $\lambda$ has a unique minimum on $\Omega$ at $x_0$ with positive definite Hessian $A=\nabla^2\lambda(x_0)$, for every neighborhood $N$ of $x_0$ one has $\inf_{x\in\Omega\setminus N}\lambda(x)>\lambda(x_0)$, and $\inf_{x\notin\Omega}\inf\sigma(H_e(x))>\lambda(x_0)$.

Let $e_1\le e_2\le\cdots$ be the eigenvalues of $K=-\Delta_y+\tfrac12\braket{y,Ay}$ on $L^2(\mathbb R^n)$. Fix $k$ such that $e_k$ is a simple eigenvalue of $K$ and fix $\delta>0$ smaller than its distance to the rest of $\sigma(K)$. Then for all sufficiently small $h$ the interval $\big(\lambda(x_0)+h(e_k-\delta),\lambda(x_0)+h(e_k+\delta)\big)$ contains exactly one eigenvalue $E_k(h)$ of $H(h)$, counted with multiplicity, and there are real numbers $a_{k,j}$ with

$$E_k(h)\sim\lambda(x_0)+h\,e_k+\sum_{j\ge3}a_{k,j}\,h^{j/2}\qquad(h\to0),$$

in the sense that the remainder after the terms up to $h^{J/2}$ is $O(h^{(J+1)/2})$ for every $J$. The corresponding eigenfunction has a matching expansion of Born–Oppenheimer form, a nuclear wave packet of width $h^{1/2}$ around $x_0$ times the electronic eigenvector of $\lambda(x)$, plus corrections.

## Context

Research level; the rigorous justification of the Born–Oppenheimer and harmonic approximations for vibrational levels. For a free molecule, translation and rotation invariance make every minimum of $\lambda$ degenerate, so the external degrees of freedom are separated or frozen before hypotheses of this type apply. The leading terms reproduce the Born–Oppenheimer surface $\lambda$ and its harmonic vibrational frequencies, determined by $A$.

## Depends on

- [Molecular Coulomb Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/molecular-coulomb-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

Let $\Pi(x)$ be the spectral projector of $\lambda(x)$ on $\Omega$, smooth by (H1)–(H2). Agmon-type estimates using (H3) localize low-lying eigenfunctions near $x_0$ up to $O(h^\infty)$. Reduce $H(h)$ by a Feshbach–Schur or Grushin problem onto $\operatorname{ran}\Pi$, obtaining an effective nuclear operator $-h^2\Delta+\lambda(x)+h^2W(x)+\cdots$ with smooth corrections from the derivatives of $\Pi$. Rescale $x=x_0+h^{1/2}y$ and Taylor expand: the operator becomes $\lambda(x_0)+h\big(K+h^{1/2}K_1+hK_2+\cdots\big)$, and Rayleigh–Schrödinger perturbation theory for the simple eigenvalue $e_k$ of $K$ yields formal series which the localization estimates turn into true asymptotics; the counting statement follows from a min–max comparison with the harmonic oscillator. Needed: Hunziker distortion and smoothness of electronic projectors, Agmon estimates, the Grushin reduction, the spectrum of the multidimensional harmonic oscillator, and semiclassical quasimode constructions.

## Sources

- M. Klein, A. Martinez, R. Seiler and X. P. Wang, *On the Born-Oppenheimer expansion for polyatomic molecules*, Communications in Mathematical Physics 143 (1992) 607–639, <https://doi.org/10.1007/bf02099269>.
