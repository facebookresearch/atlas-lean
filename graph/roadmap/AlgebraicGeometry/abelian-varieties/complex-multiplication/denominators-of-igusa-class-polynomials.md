# Prime bounds and arithmetic intersection formula for denominators of Igusa class polynomials

Every prime $p$ dividing the denominator of an Igusa class polynomial $H_{K,i}(X)$ of a primitive quartic CM field $K = \mathbb{Q}(\sqrt{-a + b\sqrt{d}})$ satisfies an explicit bound in terms of the discriminant, and its exact valuation is bounded by an arithmetic intersection formula on the Siegel moduli space $\mathcal{A}_2$.

Let $K = K_0(\sqrt{\eta})$ be a primitive quartic CM field with real quadratic subfield $K_0 = \mathbb{Q}(\sqrt{d})$ (fundamental discriminant $d > 0$) and $\eta = -a + b\sqrt{d} \in \mathcal{O}_{K_0}$ totally negative, with $d_1 = \operatorname{Tr}_{K_0/\mathbb{Q}}(-\eta) = 2a$ and $d_0 = N_{K_0/\mathbb{Q}}(\eta) = a^2 - b^2 d > 0$ (or equivalently $K = \mathbb{Q}(\sqrt{-A + B\sqrt{D}})$ in the Goren–Lauter normalization).

1. **Prime bound (Goren–Lauter):** If a rational prime $p$ divides the denominator of an Igusa class polynomial $H_{K,i}(X)$ of $K$, then there exists a smooth genus-$2$ curve $C$ with CM by $\mathcal{O}_K$ whose reduction modulo a prime above $p$ is a superspecial product of two supersingular elliptic curves $E_1 \times E_2$, yielding an embedding of $\mathcal{O}_K$ into $\operatorname{End}(E_1 \times E_2)$ and an explicit polynomial bound on $p$ in terms of the coefficients of the minimal polynomial of $\eta$ (for primitive quartic CM fields, $p < 4 d^2 a^2$ under the Goren–Lauter embedding inequality, refined to $p \le \tilde{d}_K / 64$ or explicit discriminant bounds for bad reduction).
2. **Arithmetic intersection bound (Lauter–Viray):** Writing $\mathcal{G}_1$ for the Humbert surface of split principally polarized abelian surfaces inside the Siegel moduli stack $\mathcal{A}_2$ and $\mathcal{CM}(K)$ for the CM cycle attached to $\mathcal{O}_K$, the valuation of the denominator of $H_{K,i}(X)$ at every prime $p$ is bounded explicitly by the local arithmetic intersection multiplicity $(\mathcal{CM}(K) \cdot \mathcal{G}_1)_p$, which is given in closed form by summing weighted representation numbers of binary quadratic forms attached to embeddings of $\mathcal{O}_K$ into maximal orders of the definite quaternion algebra $B_{p,\infty}$.

This denominator bound enables both complex-analytic and CRT algorithms for computing Igusa class polynomials with certified precision.

## Depends on

- [Igusa class polynomials of a primitive quartic CM field](igusa-class-polynomials-of-quartic-cm-fields.md)
- [Potential good reduction of abelian varieties with complex multiplication](good-reduction-of-cm-abelian-varieties.md)

## Proof depends on

- [Igusa class polynomials of a primitive quartic CM field](igusa-class-polynomials-of-quartic-cm-fields.md)
- [Potential good reduction of abelian varieties with complex multiplication](good-reduction-of-cm-abelian-varieties.md)

## Expansion

Break down into: (1) geometric criterion equating primes dividing denominators of $H_{K,i}$ with primes where a CM Jacobian acquires split product reduction $E_1 \times E_2$; (2) proof that such reduction forces superspeciality and yields an embedding $\mathcal{O}_K \hookrightarrow \operatorname{End}(E_1 \times E_2) \subset M_2(B_{p,\infty})$ (Goren–Lauter embedding problem); (3) Gross–Zagier / Dorman-type representation counts for arbitrary discriminants and the local arithmetic intersection multiplicity $(\mathcal{CM}(K) \cdot \mathcal{G}_1)_p$ on $\mathcal{A}_2$.

## Sources

- E. Z. Goren and K. E. Lauter, "Class invariants for quartic CM fields", *Annales de l'Institut Fourier* **57** (2007), 457–480, [doi:10.5802/aif.2264](https://doi.org/10.5802/aif.2264), Theorem 2.1.1 and Corollary 5.2.1.
- K. E. Lauter and B. Viray, "An arithmetic intersection formula for denominators of Igusa class polynomials", *American Journal of Mathematics* **137** (2015), 497–533, [doi:10.1353/ajm.2015.0010](https://doi.org/10.1353/ajm.2015.0010), Theorem 1.1 and Corollary 1.2.
