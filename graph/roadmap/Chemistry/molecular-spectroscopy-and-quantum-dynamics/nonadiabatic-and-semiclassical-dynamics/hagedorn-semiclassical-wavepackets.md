# Hagedorn Semiclassical Wavepacket Propagation Theorem

Hagedorn wavepackets form an orthonormal basis of generalized Hermite functions, and under a semiclassical Schroedinger evolution each one is carried, up to an error of order the square root of Planck's constant, to another Hagedorn wavepacket moving along the classical trajectory.

**Parameters.** Let $d\ge1$ and $\hbar>0$. Let $A,B\in\mathbb{C}^{d\times d}$ satisfy

$$
A^{T}B-B^{T}A=0,\qquad A^{*}B+B^{*}A=2I_d ,
$$

which implies that $A$ and $B$ are invertible and that $\mathrm{Re}(BA^{-1})$ is positive definite. For $a,\eta\in\mathbb{R}^d$ let

$$
\varphi_0(A,B,\hbar,a,\eta)(x)=(\pi\hbar)^{-d/4}(\det A)^{-1/2}\exp\!\Bigl(-\frac{(x-a)^{T}BA^{-1}(x-a)}{2\hbar}+\frac{i\,\eta^{T}(x-a)}{\hbar}\Bigr),
$$

and define $\varphi_k$ for multi-indices $k\in\mathbb{N}^d$ by repeated application of the raising operators $\mathcal{A}_j^{\dagger}=(2\hbar)^{-1/2}\bigl(\overline{B}^{T}(x-a)-i\overline{A}^{T}(-i\hbar\nabla-\eta)\bigr)_j$, normalized by $\varphi_{k+e_j}=(k_j+1)^{-1/2}\mathcal{A}_j^{\dagger}\varphi_k$. Then $\{\varphi_k(A,B,\hbar,a,\eta)\}_{k\in\mathbb{N}^d}$ is an orthonormal basis of $L^2(\mathbb{R}^d)$; for $A=B=I_d$ and $a=\eta=0$ it is the basis of scaled Hermite functions.

**Propagation.** Let $V\in C^3(\mathbb{R}^d;\mathbb{R})$ be bounded below with $|\partial^\alpha V(x)|\le Me^{M|x|^2}$ for $|\alpha|\le3$, and let $H=-\tfrac{\hbar^2}{2}\Delta+V$, which is essentially self-adjoint on $C_c^\infty(\mathbb{R}^d)$. Given $(A_0,B_0,a_0,\eta_0)$ as above, let $(a(t),\eta(t))$ solve $\dot a=\eta$, $\dot\eta=-\nabla V(a)$, let $\dot A=iB$, $\dot B=iV''(a(t))A$ with initial data $(A_0,B_0)$, and let $S(t)=\int_0^t\bigl(\tfrac12|\eta(s)|^2-V(a(s))\bigr)ds$; these preserve the relations above, and $(\det A(t))^{-1/2}$ is defined by continuity in $t$. Then for every $T>0$ and $k\in\mathbb{N}^d$ there exists $C=C(k,T)$ such that for all $\hbar\in(0,1]$ and $|t|\le T$

$$
\Bigl\|e^{-itH/\hbar}\varphi_k(A_0,B_0,\hbar,a_0,\eta_0)-e^{iS(t)/\hbar}\varphi_k(A(t),B(t),\hbar,a(t),\eta(t))\Bigr\|_{L^2}\le C\hbar^{1/2}.
$$

If $V$ is a polynomial of degree at most $2$, the error is zero for all $t$.

## Context

Hagedorn wavepackets give the rigorous foundation of Gaussian-based semiclassical molecular dynamics: they justify Gaussian wavepacket propagation of nuclei, provide spectral bases for molecular vibrations and underlie the Born-Oppenheimer wavepacket propagation theorems.

## Depends on

None.

## Proof depends on

None.

## Expansion

The basis property follows by checking that the ladder operators $\mathcal{A}_j,\mathcal{A}_j^{\dagger}$ obey the canonical commutation relations, which is equivalent to the two matrix relations, and that $\varphi_0$ is annihilated by every $\mathcal{A}_j$; completeness reduces to the Hermite case via a metaplectic unitary. For propagation one Taylor-expands $V$ to second order about $a(t)$; the ansatz solves the Schroedinger equation with the quadratic potential exactly, and the cubic Taylor remainder, applied to a wavepacket localized on scale $\hbar^{1/2}$, has $L^2$ norm $O(\hbar^{3/2})$, which after Duhamel's formula divided by $\hbar$ yields $O(\hbar^{1/2})$. Prerequisites include the ladder-operator algebra, completeness of Hermite functions, the metaplectic representation for quadratic Hamiltonians, essential self-adjointness of Schroedinger operators bounded below, and Duhamel estimates.

## Sources

- [G. A. Hagedorn, Semiclassical quantum mechanics I. The hbar -> 0 limit for coherent states, Commun. Math. Phys. 71, 77-93 (1980)](https://doi.org/10.1007/BF01230088)
