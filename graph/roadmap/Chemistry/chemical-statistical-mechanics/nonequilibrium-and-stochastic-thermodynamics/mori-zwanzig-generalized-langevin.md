# Mori-Zwanzig Generalized Langevin Equation

Projecting reversible dynamics onto a chosen set of observables yields an exact generalized Langevin equation with a frequency term, a memory integral and a random force orthogonal to the observables, and the memory kernel is the random-force autocorrelation.

Let $\mathcal{H}$ be a complex Hilbert space with inner product $\langle f,g\rangle$, linear in $f$ (for example $L^{2}(\mu)$ for an invariant measure $\mu$ of a Hamiltonian flow), and let $L$ be a skew-adjoint operator generating the unitary group $e^{tL}$ (the Koopman evolution). Let $A_{1},\dots,A_{n}\in D(L)$ have invertible Gram matrix $G_{jk}=\langle A_{j},A_{k}\rangle$, let $P f=\sum_{j,k}\langle f,A_{k}\rangle(G^{-1})_{kj}A_{j}$ be the orthogonal projection onto their span, and $Q=I-P$. Assume $QLA_{j}\in D(L)$ for all $j$ and that $QLQ$, with domain $D(L)\cap Q\mathcal{H}$, is skew-adjoint on $Q\mathcal{H}$. Define $A_{j}(t)=e^{tL}A_{j}$, the random forces $F_{j}(t)=e^{tQLQ}QLA_{j}$, and the matrices

$$
\Omega_{jl}=\sum_{k}\langle LA_{j},A_{k}\rangle(G^{-1})_{kl},\qquad K_{jl}(s)=\sum_{k}\langle F_{j}(s),F_{k}(0)\rangle(G^{-1})_{kl}.
$$

Then for all $t\ge0$ and all $j$,

$$
\frac{d}{dt}A_{j}(t)=\sum_{l}\Omega_{jl}A_{l}(t)-\int_{0}^{t}\sum_{l}K_{jl}(s)A_{l}(t-s)\,ds+F_{j}(t),
$$

with $\langle F_{j}(t),A_{k}\rangle=0$ for all $t,j,k$. The defining formula for $K$ is the second fluctuation-dissipation theorem: the memory kernel is the normalized autocorrelation of the orthogonal random force.

## Context

The generalized Langevin equation is the exact starting point for coarse-graining molecular dynamics, for theories of vibrational and solvation dynamics and for mode-coupling treatments of transport in liquids.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate $A_{j}(t)$ to get $e^{tL}PLA_{j}+e^{tL}QLA_{j}$; the first term is $\sum_{l}\Omega_{jl}A_{l}(t)$. Apply the Dyson (Duhamel) identity $e^{tL}u=e^{tQLQ}u+\int_{0}^{t}e^{(t-s)L}PLe^{sQLQ}u\,ds$ for $u=QLA_{j}\in D(QLQ)$. Skew-adjointness of $L$ and $F_{k}(s)\in Q\mathcal{H}$ give $\langle LF_{j}(s),A_{k}\rangle=-\langle F_{j}(s),QLA_{k}\rangle=-\langle F_{j}(s),F_{k}(0)\rangle$, which identifies $PLF_{j}(s)=-\sum_{l}K_{jl}(s)A_{l}$. Key sub-lemmas: the Duhamel formula for two generators on a common core, invariance of $D(QLQ)$ under its unitary group, and the orthogonality of $F_{j}(t)$ to the span of the $A_{k}$.

## Sources

- [H. Mori, Transport, collective motion, and Brownian motion, Prog. Theor. Phys. 33 (1965) 423-455](https://doi.org/10.1143/PTP.33.423)
- [R. Zwanzig, Memory effects in irreversible thermodynamics, Phys. Rev. 124 (1961) 983-992](https://doi.org/10.1103/PhysRev.124.983)
