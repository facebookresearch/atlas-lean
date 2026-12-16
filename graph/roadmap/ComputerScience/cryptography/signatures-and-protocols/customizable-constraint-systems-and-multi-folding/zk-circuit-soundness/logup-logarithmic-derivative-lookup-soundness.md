# LogUp logarithmic-derivative lookup argument and characteristic overflow

Over a field $\mathbb{F}$ of characteristic $p > n$, a vector $f \in \mathbb{F}^n$ has all entries in a distinct table $t \in \mathbb{F}^d$ if and only if there exist multiplicities $m \in \mathbb{F}^d$ satisfying the rational identity $\sum_{i=1}^n (X + f_i)^{-1} = \sum_{j=1}^d m_j (X + t_j)^{-1}$; when $p \le n$, soundness fails.

Let $\mathbb{F}$ be a finite field of characteristic $p$, let $t = (t_1, \dots, t_d) \in \mathbb{F}^d$ be a table with pairwise distinct entries, and let $f = (f_1, \dots, f_n) \in \mathbb{F}^n$ be a vector of $n \ge 1$ witness lookups.

**Theorem (Haböck logarithmic-derivative lookup characterization).**

1. **Soundness and completeness when $\mathrm{char}(\mathbb{F}) = p > n$:** Assume $n < p$. Then $\{f_1, \dots, f_n\} \subseteq \{t_1, \dots, t_d\}$ holds if and only if there exist field elements $m_1, \dots, m_d \in \mathbb{F}$ such that the rational-function identity

$$
\sum_{i=1}^n \frac{1}{X + f_i} = \sum_{j=1}^d \frac{m_j}{X + t_j}
$$

holds identically in $\mathbb{F}(X)$. In that case, $m_j = |\{i \in \{1, \dots, n\} : f_i = t_j\}| \bmod p$ uniquely. Evaluating at a uniformly random challenge $\alpha$ sampled from $\mathbb{F} \setminus \{-f_1, \dots, -f_n, -t_1, \dots, -t_d\}$ (with $|\mathbb{F}| > n + d$) has rational-identity evaluation error at most $\frac{n + d - 1}{|\mathbb{F}| - n - d}$, reducing the lookup check to a sum-check over committed inverses $(h_i, g_j) = ((\alpha + f_i)^{-1}, m_j (\alpha + t_j)^{-1})$ (plus the sum-check soundness error).

2. **Characteristic-$p$ multiplicity-overflow failure when $p \le n$:** Dropping the hypothesis $n < p$ makes the identity **unsound**. Specifically, if $n = p$ and $a \in \mathbb{F} \setminus \{t_1, \dots, t_d\}$ is an invalid element outside the table, setting $f = (a, a, \dots, a)$ ($p$ copies of $a$) and $m = (0, \dots, 0)$ yields

$$
\sum_{i=1}^p \frac{1}{X + a} = \frac{p}{X + a} = 0 = \sum_{j=1}^d \frac{0}{X + t_j} \qquad \text{in } \mathbb{F}(X),
$$

falsely certifying $a \in \{t_1, \dots, t_d\}$.

## Depends on

- [Soundness of the Plookup sorted-difference lookup argument](plookup-lookup-argument-soundness.md)
- [Zero-check reduction to sum-check via the equality polynomial](../../plonkish-polynomial-iops/zerocheck-reduction.md)
- [Polynomial interactive oracle proofs](../../plonkish-polynomial-iops/polynomial-iop.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/roots-and-multiplicities-of-univariate-polynomia/card-roots-le-degree.md)

## Proof depends on

- [Soundness of the Plookup sorted-difference lookup argument](plookup-lookup-argument-soundness.md)
- [Zero-check reduction to sum-check via the equality polynomial](../../plonkish-polynomial-iops/zerocheck-reduction.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/roots-and-multiplicities-of-univariate-polynomia/card-roots-le-degree.md)

## Sources

- H. Hafezi, G. Anthoine, M. Campanelli, and D. Fiore, "SoK: Lookup Table Arguments", *Financial Cryptography and Data Security*, LNCS, Springer, 2027 (logarithmic-derivative lookup lemma and characteristic-$p$ multiplicity bound $n < p$) ([DOI 10.1007/978-3-032-36694-8_23](https://doi.org/10.1007/978-3-032-36694-8_23)).
- Y. Zhang, S.-F. Sun, and D. Gu, "Efficient KZG-Based Univariate Sum-Check and Lookup Argument", *PKC 2024*, LNCS 14602, Springer, 2024, Section 2 ([DOI 10.1007/978-3-031-57722-2_13](https://doi.org/10.1007/978-3-031-57722-2_13)).
