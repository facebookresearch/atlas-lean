# Courtois–Meier algebraic linearization attack on LFSR stream ciphers

Given a filter or combiner LFSR stream cipher on an $n$-bit state whose Boolean output function $f$ has algebraic immunity $D = \mathrm{AI}(f)$, observing $O(N_D)$ keystream bits (with $N_D = \sum_{i=0}^D \binom{n}{i}$) yields degree-$D$ equations solvable by linearization in $O(N_D^\omega)$ operations.

Let $L : \mathbb{F}_2^n \to \mathbb{F}_2^n$ be an $\mathbb{F}_2$-linear state-update map (such as one or several LFSRs) and let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ be a Boolean filter function with algebraic immunity $D = \mathrm{AI}(f) \ge 1$, producing keystream bits $z_t = f(L^t(s))$ ($t = 0, 1, \dots, T - 1$) from secret initial state $s \in \mathbb{F}_2^n$.

**Theorem (Courtois–Meier, 2003).** Suppose $f$ admits nonzero annihilators $g_1 \in \mathrm{AN}(f)$ and $g_0 \in \mathrm{AN}(1 \oplus f)$ of degree at most $D$. Set $N_D = \sum_{i=0}^D \binom{n}{i}$.

1. For every clock $t \ge 0$ with $z_t = 1$, $g_1(L^t(s)) = 0$; for every clock $t \ge 0$ with $z_t = 0$, $g_0(L^t(s)) = 0$.
2. Because $L^t$ is linear, every equation $g_{z_t}(L^t(s)) = 0$ is a polynomial equation of degree at most $D$ in the $n$ unknown initial-state bits $s_1, \dots, s_n$ (working modulo $s_j^2 - s_j$).
3. Treating each of the $N_D$ squarefree monomials of degree at most $D$ as an independent linear variable (linearization, or XL/Gröbner reduction when fewer equations than $N_D$ are available), collecting $T = O(N_D)$ linearly independent keystream equations recovers the secret initial state $s$ in

$$
O\!\left(N_D^{\omega}\right) = O\!\left(\left(\sum_{i=0}^D \binom{n}{i}\right)^{\omega}\right)
$$

bit operations (where $\omega \in [2, 3]$ is the linear-algebra exponent), regardless of how high $\deg(f)$ itself may be.

## Proof sketch

Whenever $z_t = f(L^t(s)) = 1$, the annihilator identity $f \cdot g_1 = 0$ evaluates at $L^t(s)$ to $1 \cdot g_1(L^t(s)) = 0$. Symmetrically, whenever $z_t = 0$, $(1 \oplus f) \cdot g_0 = 0$ evaluates to $1 \cdot g_0(L^t(s)) = 0$. Substituting the linear expressions for the coordinates of $L^t(s)$ into a polynomial of degree at most $D$ never increases total degree (and reducing modulo $s_j^2 - s_j$ preserves degree $\le D$). Once $N_D$ linearly independent equations over the $N_D$ squarefree monomials of degree $\le D$ are collected, Gaussian elimination in $O(N_D^{\omega})$ operations solves for the degree-$1$ variables $s_1, \dots, s_n$ directly.

## Depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Courtois–Meier upper bound on algebraic immunity](courtois-meier-upper-bound-on-algebraic-immunity.md)
- [Linear feedback shift register](../../symmetric-key/pseudorandom-generator-attacks-and-transformations/linear-feedback-shift-register.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Boolean Ideal](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/boolean-ideal.md)
- [Linear feedback shift register](../../symmetric-key/pseudorandom-generator-attacks-and-transformations/linear-feedback-shift-register.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- N. T. Courtois and W. Meier, "Algebraic Attacks on Stream Ciphers with Linear Feedback", *EUROCRYPT 2003*, LNCS 2656, Springer, 2003, Sections 3–5 ([DOI 10.1007/3-540-39200-9_21](https://doi.org/10.1007/3-540-39200-9_21)).
- W. Meier, E. Pasalic, and C. Carlet, "Algebraic Attacks and Decomposition of Boolean Functions", *EUROCRYPT 2004*, LNCS 3027, Springer, 2004, Section 2 ([DOI 10.1007/978-3-540-24676-3_28](https://doi.org/10.1007/978-3-540-24676-3_28)).
