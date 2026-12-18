# Fast algebraic immunity and fast algebraic attacks on stream ciphers

If a Boolean filter function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ admits a nonzero low-degree multiplier $g$ of degree $e$ such that $f \cdot g = h$ has degree $d < n$, then Courtois's fast algebraic attack eliminates all degree-$d$ monomials linearly across time shifts, reducing online key-recovery degree from $d$ to $e$.

Let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ be a Boolean function used as the nonlinear filter of an $n$-bit linear feedback shift register with linear state-update map $L : \mathbb{F}_2^n \to \mathbb{F}_2^n$, producing keystream bits $z_t = f(L^t(s))$ ($t \ge 0$) from an unknown initial state $s \in \mathbb{F}_2^n$.

Define the *fast algebraic immunity* (Zhang–Liu–Lin, 2014; Carlet, 2021) of a nonconstant $f \in \mathcal{B}_n$ as

$$
\mathrm{FAI}(f) = \min \left( 2 \, \mathrm{AI}(f),\ \min_{\substack{g \in \mathcal{B}_n \setminus \{0\} \\ 1 \le \deg(g) < \mathrm{AI}(f)}} \bigl(\deg(g) + \deg(f \cdot g)\bigr) \right).
$$

**Theorem (Courtois, 2003).** Suppose there exist nonzero $g, h \in \mathcal{B}_n$ with $\deg(g) = e$, $\deg(h) = d$ ($1 \le e \le d$), and $f \cdot g = h$. Set $D_e = \sum_{i=0}^e \binom{n}{i}$ and $D_d = \sum_{i=0}^d \binom{n}{i}$.

1. At every clock $t \ge 0$, the keystream bit $z_t$ satisfies the polynomial relation $z_t \, g(L^t(s)) = h(L^t(s))$ in the initial state $s$.
2. Because $L$ is linear, the monomials of degree at most $d$ in $L^t(s)$ satisfy a fixed linear recurrence of order at most $D_d$ independent of $s$ (computed in a precomputation phase via Berlekamp–Massey or Gaussian elimination). Applying that linear combination across $D_d + 1$ consecutive clocks cancels $h(L^t(s))$ identically and yields linear equations involving **only** monomials of degree at most $e$ in $s$:

$$
\sum_{j=0}^{D_d} c_j \, z_{t + j} \, g(L^{t + j}(s)) = 0.
$$

Assuming the resulting system has full rank over the $D_e$ monomials of degree $\le e$, substituting the keystream into $O(D_e)$ shifted recurrences ($O(D_e D_d)$ substitution work, or faster via FFT/Berlekamp–Massey) and solving the linear system in $O(D_e^{\omega})$ operations recovers $s$ from $D_d + D_e$ keystream bits, even when $\mathrm{AI}(f)$ is large.

## Proof sketch

Since $L$ is $\mathbb{F}_2$-linear, for every $t \ge 0$ the coordinate polynomials $h(L^t(s))$ lie in the finite-dimensional $\mathbb{F}_2$-subspace $V_d \subset \mathcal{B}_n$ of dimension $D_d = \sum_{i=0}^d \binom{n}{i}$. Therefore any $D_d + 1$ consecutive functions $h(L^0(s)), h(L^1(s)), \dots, h(L^{D_d}(s))$ are linearly dependent over $\mathbb{F}_2$: there exist constants $c_0, \dots, c_{D_d} \in \mathbb{F}_2$ (not all zero, determined solely by $L$ and $h$, independent of $s$) such that $\sum_{j=0}^{D_d} c_j h(L^{t+j}(s)) = 0$ identically for all $t \ge 0$ (by applying $L^t$ to the identity for $t = 0$). Substituting $h(L^{t+j}(s)) = z_{t+j} g(L^{t+j}(s))$ cancels all degree-$d$ terms and leaves linear equations in the $D_e$ monomials of degree at most $e$ in $s$.

## Depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Linear feedback shift register](../../symmetric-key/pseudorandom-generator-attacks-and-transformations/linear-feedback-shift-register.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Dimension and distance of binary Reed–Muller codes](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-dimension-and-distance.md)
- [Linear feedback shift register](../../symmetric-key/pseudorandom-generator-attacks-and-transformations/linear-feedback-shift-register.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- N. T. Courtois, "Fast Algebraic Attacks on Stream Ciphers with Linear Feedback", *CRYPTO 2003*, LNCS 2729, Springer, 2003, Sections 2–4 ([DOI 10.1007/978-3-540-45146-4_11](https://doi.org/10.1007/978-3-540-45146-4_11)).
- Y. Zhang, M. Liu, and D. Lin, "On the immunity of rotation symmetric Boolean functions against fast algebraic attacks", *Discrete Applied Mathematics* 162, 2014, pp. 17–27, Section 2 ([DOI 10.1016/j.dam.2013.04.014](https://doi.org/10.1016/j.dam.2013.04.014)).
- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, 2021, Section 3.1.5 ([DOI 10.1017/9781108606806](https://doi.org/10.1017/9781108606806)).
