# Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem

A linear superoperator $\mathcal{L}$ on $M_d(\mathbb{C})$ ($1 \le d < \infty$) generates a CPTP quantum dynamical semigroup $\mathcal{E}_t = e^{t\mathcal{L}}$ if and only if it admits the diagonal GKSL form $\mathcal{L}(\rho) = -i[H, \rho] + \sum_k \gamma_k (L_k \rho L_k^\dagger - \frac{1}{2}\{L_k^\dagger L_k, \rho\})$ with $H = H^\dagger$ and $\gamma_k \ge 0$.

Let $d \ge 1$ be an integer and let $\mathcal{L} : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ be a complex-linear map. Denote the anticommutator by $\{A, B\} = AB + BA$ and the *dissipator* of $L \in M_d(\mathbb{C})$ by

$$
\mathcal{D}[L](\rho) = L \rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\}.
$$

**(Theorem, Gorini–Kossakowski–Sudarshan 1976; Lindblad 1976).** The one-parameter family $\mathcal{E}_t = e^{t\mathcal{L}}$ ($t \ge 0$) is a quantum dynamical semigroup of completely positive, trace-preserving maps on $M_d(\mathbb{C})$ if and only if there exist a Hermitian operator $H = H^\dagger \in M_d(\mathbb{C})$, an integer $m \le d^2 - 1$, nonnegative rates $\gamma_1, \dots, \gamma_m \ge 0$, and jump (Lindblad) operators $L_1, \dots, L_m \in M_d(\mathbb{C})$ such that for every $\rho \in M_d(\mathbb{C})$,

$$
\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k \left(L_k \rho L_k^\dagger - \frac{1}{2}\{L_k^\dagger L_k, \rho\}\right).
$$

Equivalently, fixing any Hilbert–Schmidt orthonormal basis $\{F_j\}_{j=0}^{d^2 - 1}$ of $M_d(\mathbb{C})$ with $F_0 = d^{-1/2} I$ and $\operatorname{Tr}(F_j) = 0$ for $j \ge 1$, $\mathcal{L}$ generates a CPTP semigroup if and only if there exist a traceless Hermitian matrix $H$ and a positive semidefinite Kossakowski matrix $G = (g_{jk})_{j,k=1}^{d^2-1} \ge 0$ such that

$$
\mathcal{L}(\rho) = -i[H, \rho] + \sum_{j,k=1}^{d^2-1} g_{jk}\left(F_j \rho F_k^\dagger - \frac{1}{2}\{F_k^\dagger F_j, \rho\}\right).
$$

Moreover, in the Heisenberg picture on $\mathcal{B}(\mathcal{H})$ for a separable Hilbert space $\mathcal{H}$, a bounded generator $\mathcal{L}^\dagger$ generates a norm-continuous semigroup of normal, completely positive, unital maps on $\mathcal{B}(\mathcal{H})$ if and only if it takes the dual Lindblad form $\mathcal{L}^\dagger(A) = i[H, A] + \sum_k (L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\})$ with bounded $H = H^\dagger$, bounded $L_k$, and strongly ($\sigma$-weakly) convergent sum $\sum_k L_k^\dagger L_k \in \mathcal{B}(\mathcal{H})$ (Lindblad 1976, Theorem 2).

## Proof sketch

For sufficiency in finite dimension, split $\mathcal{L} = \mathcal{L}_K + \Phi$, where $\mathcal{L}_K(\rho) = K\rho + \rho K^\dagger$ with $K = -iH - \frac{1}{2}\sum_k \gamma_k L_k^\dagger L_k$ and $\Phi(\rho) = \sum_k \gamma_k L_k \rho L_k^\dagger$. For every $s \ge 0$, $e^{s\mathcal{L}_K}(\rho) = e^{sK}\rho e^{sK^\dagger}$ is completely positive, and $e^{s\Phi} = \sum_{r=0}^\infty \frac{s^r}{r!}\Phi^r$ is a convergent sum of completely positive maps, hence completely positive. By the Lie–Trotter product formula, $e^{t\mathcal{L}} = \lim_{n \to \infty}(e^{(t/n)\mathcal{L}_K} e^{(t/n)\Phi})^n$ is a limit of compositions of completely positive maps, hence completely positive; trace preservation follows from $\operatorname{Tr}\mathcal{L}(\rho) = 0$ by cyclicity of the trace.

Necessity expands $\mathcal{E}_t(\rho) = \sum_{j,k=0}^{d^2-1} c_{jk}(t) F_j \rho F_k^\dagger$ with $C(t) = (c_{jk}(t)) \ge 0$ by complete positivity. Differentiating at $t = 0$ where $c_{00}(0) = d$ and all other entries vanish gives $g_{jk} = \lim_{t \to 0^+} c_{jk}(t)/t$ for $j, k \ge 1$; positivity of the principal submatrix $(c_{jk}(t))_{j,k\ge 1}$ forces $G = (g_{jk}) \ge 0$. Trace preservation $\operatorname{Tr}\mathcal{L}(\rho) = 0$ determines the Hermitian part of the $j = 0$ terms as $-\frac{1}{2}\sum_{j,k} g_{jk}\{F_k^\dagger F_j, \rho\}$, while the skew-Hermitian part yields $-i[H, \rho]$. Diagonalizing $G \ge 0$ produces the canonical diagonal form with eigenvalues $\gamma_k \ge 0$.

## Depends on

- [Quantum dynamical semigroup](quantum-dynamical-semigroup.md)
- [Quantum channel](../quantum-channel.md)

## Proof depends on

- [Quantum dynamical semigroup](quantum-dynamical-semigroup.md)
- [Quantum channel](../quantum-channel.md)

## Sources

- V. Gorini, A. Kossakowski and E. C. G. Sudarshan, *Completely positive dynamical semigroups of $N$-level systems*, J. Math. Phys. 17 (1976), 821–825, Theorem 2.2. [https://doi.org/10.1063/1.522979](https://doi.org/10.1063/1.522979)
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976), 119–130, Theorem 2. [https://doi.org/10.1007/BF01608499](https://doi.org/10.1007/BF01608499)
- H.-P. Breuer and F. Petruccione, *The Theory of Open Quantum Systems*, Oxford University Press, 2002 (2007 reprint), Section 3.2.2. [https://doi.org/10.1093/acprof:oso/9780199213900.001.0001](https://doi.org/10.1093/acprof:oso/9780199213900.001.0001)
