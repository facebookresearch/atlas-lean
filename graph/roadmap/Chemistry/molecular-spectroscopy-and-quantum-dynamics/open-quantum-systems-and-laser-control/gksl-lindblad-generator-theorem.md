# Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem

A bounded generator of a norm-continuous semigroup of completely positive, trace-preserving maps on density operators is exactly a Hamiltonian commutator plus a sum of Lindblad dissipators; for an $N$-level system the dissipative part is fixed by a unique positive semidefinite coefficient matrix.

Let $\mathcal H$ be a separable complex Hilbert space, $\mathcal B(\mathcal H)$ the bounded operators, $\mathcal T(\mathcal H)$ the trace-class operators with trace norm, and fix $\hbar>0$. A map $\Phi$ on $\mathcal T(\mathcal H)$ is completely positive (CP) if $\Phi\otimes\mathrm{id}_{n}$ maps positive operators to positive operators for every $n\ge 1$, and trace preserving (TP) if $\operatorname{tr}\Phi(\rho)=\operatorname{tr}\rho$ for all $\rho$.

**Theorem (Lindblad).** Let $\mathcal L$ be a bounded linear map on $\mathcal T(\mathcal H)$. Then $e^{t\mathcal L}$ is CP and TP for every $t\ge 0$ if and only if there exist a self-adjoint $H\in\mathcal B(\mathcal H)$ and a finite or countable family $(L_k)_{k\in I}\subset\mathcal B(\mathcal H)$ such that $\sum_{k}L_k^{\dagger}L_k$ converges strongly to a bounded operator and, for all $\rho\in\mathcal T(\mathcal H)$,

$$
\mathcal L(\rho)=-\frac{i}{\hbar}[H,\rho]+\sum_{k\in I}\Big(L_k\rho L_k^{\dagger}-\frac12\big\{L_k^{\dagger}L_k,\rho\big\}\Big),
$$

the series converging in trace norm.

**Theorem (Gorini-Kossakowski-Sudarshan, $\dim\mathcal H=N<\infty$).** Let $F_1,\dots,F_{N^2-1}$ be an orthonormal basis, for the inner product $\langle A,B\rangle=\operatorname{tr}(A^{\dagger}B)$, of the traceless $N\times N$ matrices. A linear map $\mathcal L$ on $N\times N$ matrices generates a CP TP semigroup if and only if

$$
\mathcal L(\rho)=-\frac{i}{\hbar}[H,\rho]+\sum_{j,l=1}^{N^2-1}c_{jl}\Big(F_j\rho F_l^{\dagger}-\frac12\big\{F_l^{\dagger}F_j,\rho\big\}\Big)
$$

with $H=H^{\dagger}$, $\operatorname{tr}H=0$, and $c=(c_{jl})$ a positive semidefinite $(N^2-1)\times(N^2-1)$ matrix; under the normalization $\operatorname{tr}H=0$ both $H$ and $c$ are uniquely determined by $\mathcal L$. Diagonalizing $c=U\operatorname{diag}(\gamma_1,\dots,\gamma_{N^2-1})U^{\dagger}$ gives jump operators $L_k=\sqrt{\gamma_k}\sum_j U_{jk}F_j$, so at most $N^2-1$ jump operators are needed. Conversely, any two Lindblad forms of the same $\mathcal L$ are related by $L_k\mapsto\sum_j u_{kj}L_j$ with $u$ unitary (padding with zero operators) and by $L_k\mapsto L_k+a_k\mathbf 1$, $H\mapsto H+\frac{\hbar}{2i}\sum_k(\overline{a_k}L_k-a_kL_k^{\dagger})+b\mathbf 1$ with $a_k\in\mathbb C$, $b\in\mathbb R$.

## Context

This is the structure theorem behind every Markovian quantum master equation used for molecular relaxation, optical Bloch equations and dissipative spectroscopy: positivity of all reduced density matrices, including those entangled with spectator degrees of freedom, forces the Lindblad form.

## Depends on

None.

## Proof depends on

None.

## Expansion

Necessity: complete positivity of $e^{t\mathcal L}$ for small $t$ makes the dual generator conditionally completely positive, and the Stinespring or Kraus representation of $e^{t\mathcal L}$ differentiated at $t=0$ yields a CP part $\rho\mapsto\sum_kL_k\rho L_k^{\dagger}$ plus a term $K\rho+\rho K^{\dagger}$; trace preservation fixes $K+K^{\dagger}=-\sum_kL_k^{\dagger}L_k$, and $\frac{i}{\hbar}H$ is the anti-Hermitian part of $K$. In finite dimensions this is done by expanding $\mathcal L$ in the basis $\{F_j\}\cup\{N^{-1/2}\mathbf 1\}$ and showing that the coefficient block on traceless operators is positive semidefinite by testing $\mathcal L\otimes\mathrm{id}$ on the maximally entangled state projected orthogonally to it. Sufficiency: the generator splits as a CP map plus $\rho\mapsto K\rho+\rho K^{\dagger}$, and the Lie-Trotter product formula expresses $e^{t\mathcal L}$ as a norm limit of compositions of CP maps. Prerequisites are the Kraus and Stinespring theorems for normal CP maps, the Choi-matrix characterization of complete positivity, conditional complete positivity, and the Trotter formula for bounded generators.

## Sources

- [G. Lindblad, On the generators of quantum dynamical semigroups, Commun. Math. Phys. 48, 119-130 (1976)](https://doi.org/10.1007/BF01608499)
- [V. Gorini, A. Kossakowski, E. C. G. Sudarshan, Completely positive dynamical semigroups of N-level systems, J. Math. Phys. 17, 821-825 (1976)](https://doi.org/10.1063/1.522979)
