# Equivalence of R1CS and quadratic arithmetic programs

Over any finite field $\mathbb{F}$ of size at least $d$, every $d$-constraint R1CS instance is equivalent via Lagrange interpolation to a degree-$d$ quadratic arithmetic program with identical witness assignments.

Let $\mathbb{F}$ be a finite field with $|\mathbb{F}| \ge d \ge 1$, and let $(A, B, C) \in (\mathbb{F}^{d \times (m+1)})^3$ define a Rank-1 Constraint System with $d$ constraints and $\ell \le m$ public inputs, where a vector $z = (1, a_1, \dots, a_m) \in \mathbb{F}^{m+1}$ satisfies the R1CS if $(A z)_j \cdot (B z)_j = (C z)_j$ for every $1 \le j \le d$. Choose $d$ distinct evaluation points $r_1, \dots, r_d \in \mathbb{F}$, set $Z(X) = \prod_{j=1}^d (X - r_j)$, and for each $0 \le i \le m$ let $u_i, v_i, w_i \in \mathbb{F}_{<d}[X]$ be the unique Lagrange interpolating polynomials satisfying $u_i(r_j) = A_{j,i}$, $v_i(r_j) = B_{j,i}$, and $w_i(r_j) = C_{j,i}$ for all $1 \le j \le d$.

**Theorem.** A vector $z = (1, a_1, \dots, a_m)$ satisfies the R1CS $(A, B, C)$ if and only if $((a_1, \dots, a_\ell), (a_{\ell+1}, \dots, a_m))$ belongs to the QAP relation $\mathcal{R}_{\mathcal{Q}}$ defined by $(\{u_i, v_i, w_i\}_{i=0}^m, Z)$.

## Proof sketch

Let $U(X) = \sum_{i=0}^m a_i u_i(X)$, $V(X) = \sum_{i=0}^m a_i v_i(X)$, and $W(X) = \sum_{i=0}^m a_i w_i(X)$. By linearity of evaluation at each $r_j$, $U(r_j) = (A z)_j$, $V(r_j) = (B z)_j$, and $W(r_j) = (C z)_j$. Because the points $r_1, \dots, r_d$ are pairwise distinct, the polynomial $P(X) = U(X) V(X) - W(X)$ of degree at most $2d - 2$ is divisible by $Z(X) = \prod_{j=1}^d (X - r_j)$ if and only if $P(r_j) = 0$ for every $1 \le j \le d$, which is identically the R1CS condition; the quotient $h = P / Z$ then has degree at most $(2d - 2) - d = d - 2$.

## Depends on

- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)
- [Rank-1 constraint systems](../../relaxed-r1cs-folding-schemes/rank-one-constraint-system.md)
- [Satisfying pair](../../relaxed-r1cs-folding-schemes/is-satisfying.md)

## Proof depends on

- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)
- [Rank-1 constraint systems](../../relaxed-r1cs-folding-schemes/rank-one-constraint-system.md)
- [Satisfying pair](../../relaxed-r1cs-folding-schemes/is-satisfying.md)

## Sources

- R. Gennaro, C. Gentry, B. Parno, and M. Raykova, "Quadratic Span Programs and Succinct NIZKs without PCPs", *EUROCRYPT 2013*, LNCS 7881, Section 5 ([DOI 10.1007/978-3-642-38348-9_37](https://doi.org/10.1007/978-3-642-38348-9_37)).
- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security, 2022, Chapter 17 ([DOI 10.1561/9781638281252](https://doi.org/10.1561/9781638281252)).
