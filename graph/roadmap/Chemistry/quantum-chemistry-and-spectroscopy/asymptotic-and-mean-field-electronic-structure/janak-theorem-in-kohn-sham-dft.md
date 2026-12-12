# Janak's theorem in Kohn–Sham density-functional theory

In Kohn–Sham theory with fractional occupation numbers, the derivative of the total energy with respect to the occupation of an orbital equals that orbital's eigenvalue: $\partial E/\partial n_i=\varepsilon_i$, both at fixed orbitals and along self-consistent families.

Setting (finite-dimensional discretization). Let $\mathfrak h=\mathbb C^d$ be a one-particle space (a finite orbital basis or real-space grid), $h$ a Hermitian operator on $\mathfrak h$ (the discretized $-\frac12\Delta$ plus external potential, in Hartree atomic units), and $G$ a real $C^1$ function on Hermitian $d\times d$ matrices (for Kohn–Sham, $G(\gamma)=J(\rho_\gamma)+E_{\mathrm{xc}}(\rho_\gamma)$, Hartree plus exchange–correlation energy of the density $\rho_\gamma$, a linear function of $\gamma$). Write $\nabla G(\gamma)$ for the Hermitian matrix with $\frac d{dt}G(\gamma+tA)|_{t=0}=\operatorname{tr}(\nabla G(\gamma)A)$, and $h_\gamma=h+\nabla G(\gamma)$ for the effective (Kohn–Sham) Hamiltonian. For $M\le d$, occupations $n\in[0,1]^M$ and an orthonormal family $\varphi_1,\dots,\varphi_M$ put

$$\gamma=\sum_{i=1}^Mn_i|\varphi_i\rangle\langle\varphi_i|,\qquad E(n,\varphi)=\sum_{i=1}^Mn_i\langle\varphi_i,h\varphi_i\rangle+G(\gamma).$$

Theorem.

1. For fixed $\varphi$, $\dfrac{\partial E}{\partial n_i}(n,\varphi)=\langle\varphi_i,h_\gamma\varphi_i\rangle$.
2. If $\varphi$ is self-consistent, $h_\gamma\varphi_i=\varepsilon_i\varphi_i$ for all $i$, then $\dfrac{\partial E}{\partial n_i}(n,\varphi)=\varepsilon_i$.
3. If $U\subset(0,1)^M$ is open and $n\mapsto\varphi(n)$ is a $C^1$ map into orthonormal families that are self-consistent for every $n\in U$, with eigenvalues $\varepsilon_i(n)$, then $\mathcal E(n)=E(n,\varphi(n))$ satisfies $\dfrac{\partial\mathcal E}{\partial n_i}(n)=\varepsilon_i(n)$ on $U$.

## Context

Graduate. Janak's theorem gives Kohn–Sham eigenvalues an exact meaning as occupation derivatives, the density-functional analogue of Koopmans' theorem in Hartree–Fock theory. Combined with piecewise linearity of the exact energy in the electron number, it shows that the highest occupied exact Kohn–Sham eigenvalue equals minus the ionization energy, assuming the exact exchange–correlation functional is differentiable along fractional occupations and the densities are ensemble $v$-representable.

## Depends on

- [Kohn–Sham equations](../density-functional-theory/kohn-sham-equations.md)

## Proof depends on

None.

## Expansion

Part 1: $\gamma$ depends linearly on $n$ with $\partial\gamma/\partial n_i=|\varphi_i\rangle\langle\varphi_i|$, so the chain rule gives $\langle\varphi_i,h\varphi_i\rangle+\operatorname{tr}(\nabla G(\gamma)|\varphi_i\rangle\langle\varphi_i|)=\langle\varphi_i,h_\gamma\varphi_i\rangle$. Part 2 follows from part 1 and $\|\varphi_i\|=1$. Part 3: by the chain rule $\partial_i\mathcal E=\partial_{n_i}E+\sum_jD_{\varphi_j}E[\partial_i\varphi_j]$, and the orbital derivative is $D_{\varphi_j}E[\delta]=2n_j\operatorname{Re}\langle\delta,h_\gamma\varphi_j\rangle=2n_j\varepsilon_j\operatorname{Re}\langle\delta,\varphi_j\rangle$ by self-consistency; differentiating $\|\varphi_j(n)\|^2=1$ gives $\operatorname{Re}\langle\partial_i\varphi_j,\varphi_j\rangle=0$, so the orbital terms vanish and $\partial_i\mathcal E=\varepsilon_i$ by part 2. Missing prerequisites: the gradient of a $C^1$ function on Hermitian matrices with respect to the trace pairing, and the finite-dimensional Kohn–Sham energy functional with fractional occupations.

## Sources

- J. F. Janak, *Proof that $\partial E/\partial n_i=\varepsilon_i$ in density-functional theory*, Physical Review B 18 (1978), no. 12, 7165–7168. <https://doi.org/10.1103/physrevb.18.7165>
