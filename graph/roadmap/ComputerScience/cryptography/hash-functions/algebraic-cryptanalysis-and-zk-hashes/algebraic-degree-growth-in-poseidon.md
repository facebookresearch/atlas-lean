# Algebraic degree growth and invariant subspace trails in Poseidon

Each round of Poseidon multiplies total polynomial degree by at most $\alpha$, giving univariate degree at most $\min(\alpha^{R_F + R_P}, p - 1)$ and multivariate degree at most $\min(\alpha^{R_F + R_P}, t(p - 1))$, while any $M$-invariant subspace inside $\{x_1 = 0\}$ bypasses all partial-round S-boxes.

Let $\Pi_{\mathrm{Poseidon}} : \mathbb{F}_p^t \to \mathbb{F}_p^t$ be a Poseidon permutation with S-box exponent $\alpha \ge 3$ ($\gcd(\alpha, p - 1) = 1$), MDS matrix $M \in \mathbb{F}_p^{t \times t}$, $R_F = 2 R_f$ full rounds, and $R_P$ partial rounds. Let $\mathcal{I} = \{x \in \mathbb{F}_p^t : x_1 = 0\}$ be the $(t - 1)$-dimensional hyperplane of states whose active partial-round S-box input is zero.

**Theorem (Grassi et al., 2021; Keller–Rosemarin, 2021; Grassi–Rechberger–Schofnegger, 2021).**

1. **Upper bound on algebraic degree:** After $R = R_F + R_P$ rounds, every output coordinate of $\Pi_{\mathrm{Poseidon}}(x)$ has univariate degree at most $\min(\alpha^{R_F + R_P}, p - 1)$ along any affine line $x(T) = u + T v$, and total multivariate degree at most $\min(\alpha^{R_F + R_P}, t(p - 1))$ over $\mathbb{F}_p^t$.
2. **Invariant subspace trail bypass through partial rounds (Keller–Rosemarin, 2021; Grassi–Rechberger–Schofnegger, 2021):** If $U \subseteq \mathcal{I}$ is a nonzero $M$-invariant linear subspace ($M(U) = U$), then for every coset $a + U$ and every partial round, the partial S-box acts as an affine translation on $a + U$ (because the first coordinate $x_1$ is constant across $a + U$), so all $R_P$ partial rounds reduce to a single affine map on $a + U$ without increasing algebraic degree. The largest $M$-invariant subspace contained in $\mathcal{I}$ is $\bigcap_{i=0}^{t-1} \ker(e_1^{\mathsf T} M^i)$, which equals $\{0\}$ if and only if the Krylov vectors $\{e_1^{\mathsf T}, e_1^{\mathsf T} M, \dots, e_1^{\mathsf T} M^{t-1}\}$ span $(\mathbb{F}_p^t)^*$.

## Proof sketch

For (1), adding round constants and multiplying by $M$ preserve total degree, while raising a coordinate polynomial of degree $D$ to the $\alpha$-th power yields degree at most $\alpha D$; induction over $R_F + R_P$ rounds gives $\deg \le \alpha^{R_F + R_P}$, while reduction modulo $x_j^p - x_j$ caps univariate degree at $p - 1$ and $t$-variable degree at $t(p - 1)$. For (2), let $x, x' \in a + U$, so $x - x' \in U \subseteq \mathcal{I}$, hence $x_1 = x'_1 = a_1$. Thus the partial S-box maps $x \mapsto (a_1^\alpha, x_2, \dots, x_t) = x + (a_1^\alpha - a_1) e_1$, a constant translation on $a + U$. Applying $M$ sends $a + U$ to $M(a + (a_1^\alpha - a_1) e_1) + U$ since $M(U) = U$. Induction across all $R_P$ partial rounds shows the entire middle layer acts affinely on $a + U$. A vector $u$ generates an $M$-invariant subspace inside $\mathcal{I}$ iff $e_1^{\mathsf T} M^i u = 0$ for all $i \ge 0$, which by Cayley–Hamilton holds iff $e_1^{\mathsf T} M^i u = 0$ for all $0 \le i < t$, so no nonzero such $u$ exists iff $\{e_1^{\mathsf T} M^i\}_{i=0}^{t-1}$ spans $(\mathbb{F}_p^t)^*$.

## Remarks

The source's claims beyond the statement above. L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger, "Poseidon: A New Hash Function for Zero-Knowledge Proof Systems", *USENIX Security Symposium 2021*, Section 5.5.2, Eq. (3), estimate that at a security level of $\kappa$ bits the [Jakobsen–Knudsen interpolation attack](jakobsen-knudsen-interpolation-attack.md) covers the permutation with S-box $x^\alpha$ for every number of rounds with

$$
R_F + R_P \le \bigl\lceil \log_\alpha 2 \cdot \min\{\kappa, \log_2 p\} \bigr\rceil + \lceil \log_\alpha t \rceil.
$$

This is an estimate of the designers, tied to how many monomials the interpolation polynomial has, a number estimated from the degree; the round numbers of the article are chosen from it and from the article's estimates for the other attacks (Section 5.3), before the security margin of Section 5.4 is added.

## Depends on

- [Hades design strategy and the Poseidon permutation](hades-and-poseidon-permutation.md)
- [Jakobsen–Knudsen interpolation attack on low-degree algebraic ciphers](jakobsen-knudsen-interpolation-attack.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof depends on

- [Hades design strategy and the Poseidon permutation](hades-and-poseidon-permutation.md)
- [Jakobsen–Knudsen interpolation attack on low-degree algebraic ciphers](jakobsen-knudsen-interpolation-attack.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger, "Poseidon: A New Hash Function for Zero-Knowledge Proof Systems", *USENIX Security Symposium 2021*, Section 5.5.2 (the interpolation estimate, Eq. (3)), with Sections 5.3 and 5.4 for the choice of the round numbers ([USENIX Security 2021](https://www.usenix.org/conference/usenixsecurity21/presentation/grassi)).
- N. Keller and A. Rosemarin, "Mind the Middle Layer: The HADES Design Strategy Revisited", *EUROCRYPT 2021*, LNCS 12697, Springer, 2021, Section 1.2 (Theorems 1 and 2) and Section 5 (their proofs, for the Cauchy matrices of Starkad over binary fields) ([DOI 10.1007/978-3-030-77886-6_2](https://doi.org/10.1007/978-3-030-77886-6_2)).
- L. Grassi, C. Rechberger, and M. Schofnegger, "Proving Resistance Against Infinitely Long Subspace Trails: How to Choose the Linear Layer", *IACR Transactions on Symmetric Cryptology* 2021(2), 2021, Sections 3–4 ([DOI 10.46586/tosc.v2021.i2.314-352](https://doi.org/10.46586/tosc.v2021.i2.314-352)).
