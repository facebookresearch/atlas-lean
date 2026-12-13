# Kohn–Sham energy with fractional occupations

In a finite orbital basis, the Kohn–Sham energy with fractional occupation numbers is a function of occupations $n_i\in[0,1]$ and orthonormal orbitals $\varphi_i$, built from a one-body operator and a $C^1$ function of the one-particle density matrix $\gamma=\sum_in_i|\varphi_i\rangle\langle\varphi_i|$.

Definition. Let $d\ge1$, let $\mathfrak h=\mathbb C^d$ be the one-particle space (a finite orbital basis or a real-space grid) and let $\mathrm{Herm}(d)$ be the real vector space of Hermitian $d\times d$ matrices with the inner product $(A,B)\mapsto\operatorname{tr}(AB)$. The data are:

- a one-body operator $h\in\mathrm{Herm}(d)$ (for Kohn–Sham theory, the discretized kinetic energy plus external potential);
- a real function $G$ on $\mathrm{Herm}(d)$ that is continuously differentiable (for Kohn–Sham theory, $G(\gamma)=J(\rho_\gamma)+E_{\mathrm{xc}}(\rho_\gamma)$, the Hartree plus exchange–correlation energy of the density $\rho_\gamma$, a linear function of $\gamma$).

The gradient $\nabla G(\gamma)\in\mathrm{Herm}(d)$ is the unique Hermitian matrix with $\frac d{dt}G(\gamma+tA)\big|_{t=0}=\operatorname{tr}(\nabla G(\gamma)A)$ for all $A\in\mathrm{Herm}(d)$, and the effective (Kohn–Sham) Hamiltonian at $\gamma$ is $h_\gamma=h+\nabla G(\gamma)$. For $1\le M\le d$, occupations $n=(n_1,\dots,n_M)\in[0,1]^M$ and an orthonormal family $\varphi=(\varphi_1,\dots,\varphi_M)$ in $\mathfrak h$, put

$$\gamma(n,\varphi)=\sum_{i=1}^Mn_i|\varphi_i\rangle\langle\varphi_i|,\qquad E(n,\varphi)=\sum_{i=1}^Mn_i\langle\varphi_i,h\varphi_i\rangle+G\big(\gamma(n,\varphi)\big)=\operatorname{tr}\big(h\gamma(n,\varphi)\big)+G\big(\gamma(n,\varphi)\big).$$

The family $\varphi$ is self-consistent at $n$ if $h_{\gamma(n,\varphi)}\varphi_i=\varepsilon_i\varphi_i$ for some real $\varepsilon_i$, $i=1,\dots,M$; the $\varepsilon_i$ are its orbital energies.

## Context

Graduate. Janak differentiates the total energy of density-functional theory with respect to an orbital occupation (abstract of his paper); this page fixes a finite-dimensional form of that energy, for which [Janak's theorem](janak-theorem-in-kohn-sham-dft.md) is stated. For occupations in $\{0,1\}$ and the continuum one-particle space, the energy is the Kohn–Sham energy of the occupied orbitals in the [Kohn–Sham equations](kohn-sham-equations.md).

## Depends on

- [Kohn–Sham equations](kohn-sham-equations.md)

## Proof depends on

None.

## Sources

- J. F. Janak, *Proof that $\partial E/\partial n_i=\varepsilon_i$ in density-functional theory*, Physical Review B 18 (1978), no. 12, 7165–7168; the abstract describes the total energy of density-functional theory as a function of orbital occupations. <https://doi.org/10.1103/physrevb.18.7165>
