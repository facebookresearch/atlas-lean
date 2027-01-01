# Perdew–Parr–Levy–Balduz fractional-electron piecewise linearity and derivative discontinuity theorem

For ensembles with fractional average electron number, the ground state energy is the lower convex envelope of the integer energies; when these are convex in $N$ it is piecewise linear, and its slope can jump at each integer $N\ge1$, from minus the ionization energy $I_N$ to minus the electron affinity $A_N$, by $I_N-A_N\ge0$. The jump can be zero, for example where the energy no longer decreases when electrons are added or removed.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q\ge1$ spin states, and clamped nuclei with charges $Z_k > 0$ at distinct $R_k$. On the fermionic Fock space $\mathcal F=\bigoplus_{n\ge0}\mathcal H_n$, $\mathcal H_n=L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^n)$, let $H=\bigoplus_nH_n$ with $H_n$ the clamped-nuclei Hamiltonian of $n$ electrons (nuclear repulsion included, $H_0$ the nuclear repulsion constant), and $E_n=\inf\operatorname{spec}H_n$. For $M\ge0$ define the ensemble energy

$$\mathcal E(M)=\inf\Big\{\operatorname{Tr}(H\Gamma):\Gamma=\bigoplus_n\Gamma_n,\ \Gamma_n\ge0,\ \sum_n\operatorname{tr}\Gamma_n=1,\ \sum_nn\operatorname{tr}\Gamma_n=M\Big\},$$

over density matrices commuting with the number operator and of finite energy. The operators $H_n$ generalize the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges $Z_k>0$ and $q$ spin states, with the nuclear repulsion added as that page allows.

Theorem.

1. $\mathcal E(M)=\inf\{\sum_np_nE_n:p_n\ge0,\ \sum_np_n=1,\ \sum_nnp_n=M\}$, the lower convex envelope of $n\mapsto E_n$ evaluated at $M$. In particular $\mathcal E$ is convex and nonincreasing.
2. Let $N\ge1$ and suppose $\mathcal E(n)=E_n$ for $n\in\{N-1,N,N+1\}$ (this holds for every $n$ when $n\mapsto E_n$ is convex). Then for $\omega\in[0,1]$

    $$\mathcal E(N-1+\omega)=(1-\omega)E_{N-1}+\omega E_N,\qquad\mathcal E(N+\omega)=(1-\omega)E_N+\omega E_{N+1},$$

    so the one-sided derivatives at $N$ are $\mathcal E'(N^-)=E_N-E_{N-1}=-I_N$ and $\mathcal E'(N^+)=E_{N+1}-E_N=-A_N$, with ionization energy $I_N$ and electron affinity $A_N$. The jump $\mathcal E'(N^+)-\mathcal E'(N^-)=I_N-A_N\ge0$ is the fundamental gap.

## Context

Graduate/research. Perdew, Parr, Levy and Balduz derived this for ensemble density-functional theory: the exact chemical potential can jump at integer electron numbers. Along a branch of densities that varies continuously with the electron number, the external and Hartree parts of the Kohn–Sham potential vary continuously, so a jump of the potential, and the part of the fundamental gap that it accounts for, comes from the exchange–correlation potential; the total Kohn–Sham potential then jumps as well. Convexity of $n\mapsto E_n$ is assumed here. The abstract of Perdew, Parr, Levy and Balduz states that the curve of lowest average energy versus electron number is a series of straight line segments with slope discontinuities at integers, and that as the electron number increases through an integer $M$ the chemical potential jumps from $E_M-E_{M-1}$ to $E_{M+1}-E_M$; [Janak's theorem](janak-theorem-in-kohn-sham-dft.md) relates these slopes to Kohn–Sham orbital energies.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

None.

## Expansion

Part 1: for any admissible $\Gamma$ put $p_n=\operatorname{tr}\Gamma_n$; then $\operatorname{Tr}(H\Gamma)\ge\sum_np_nE_n$, and conversely, for any probability vector $p$ with mean $M$ and any $\varepsilon > 0$, choosing $\Gamma_n=p_n|\Psi_n\rangle\langle\Psi_n|$ with $\langle\Psi_n,H_n\Psi_n\rangle\le E_n+\varepsilon$ gives energy within $\varepsilon$ of $\sum_np_nE_n$. The infimum of $\sum p_nE_n$ over probability vectors with mean $M$ is the lower convex envelope by elementary convex geometry. Monotonicity follows from $E_{n+1}\le E_n$, proved by placing an extra electron far away. Part 2: the graph of $\mathcal E$ is the lower boundary of the convex hull of the points $\{(n,E_n):n\in\mathbb N_0\}$, a piecewise linear curve whose breakpoints lie among the integers $n$ with $\mathcal E(n)=E_n$. The hypothesis puts $(N-1,E_{N-1})$, $(N,E_N)$ and $(N+1,E_{N+1})$ on this lower boundary, so on $[N-1,N]$ and on $[N,N+1]$ the curve coincides with the chord between consecutive points, and the one-sided derivatives at $N$ are the chord slopes. Missing prerequisites: Fock-space density matrices commuting with the number operator, and the lower convex envelope of a function on $\mathbb N_0$.

## Sources

- John P. Perdew, Robert G. Parr, Mel Levy and Jose L. Balduz, *Density-Functional Theory for Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters 49 (1982), no. 23, 1691–1694; abstract. <https://doi.org/10.1103/physrevlett.49.1691>
