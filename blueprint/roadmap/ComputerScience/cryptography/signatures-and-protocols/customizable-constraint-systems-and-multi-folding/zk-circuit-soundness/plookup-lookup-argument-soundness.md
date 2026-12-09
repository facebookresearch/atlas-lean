# Soundness of the Plookup sorted-difference lookup argument

Given witness values $f \in \mathbb{F}^n$ and a table $t \in \mathbb{F}^d$ of distinct entries with $d \ge 2$, the Plookup polynomial identity $F(\beta, \gamma) = G(\beta, \gamma)$ holds in $\mathbb{F}[\beta, \gamma]$ if and only if every entry of $f$ appears in $t$, yielding soundness error at most $2(n + d - 1)/|\mathbb{F}|$.

Let $\mathbb{F}$ be a finite field, $t = (t_1, \dots, t_d) \in \mathbb{F}^d$ a lookup table of size $d \ge 2$ with pairwise distinct entries, and $f = (f_1, \dots, f_n) \in \mathbb{F}^n$ a vector of $n \ge 1$ witness lookups. Let $s = (s_1, \dots, s_{n+d}) \in \mathbb{F}^{n+d}$ be a prover-supplied vector intended to equal the multiset union $f \cup t$ sorted in the order of $t$.

Define the bivariate polynomials $F, G \in \mathbb{F}[\beta, \gamma]$ by

$$
F(\beta, \gamma) = (1 + \beta)^n \prod_{i=1}^n (\gamma + f_i) \prod_{j=1}^{d-1} \bigl(\gamma(1 + \beta) + t_j + \beta t_{j+1}\bigr),
$$

$$
G(\beta, \gamma) = \prod_{k=1}^{n+d-1} \bigl(\gamma(1 + \beta) + s_k + \beta s_{k+1}\bigr).
$$

**Theorem (Gabizon–Williamson Plookup characterization).**

1. **Exact polynomial characterization ($d \ge 2$):** There exists a vector $s \in \mathbb{F}^{n+d}$ such that $F(\beta, \gamma) = G(\beta, \gamma)$ identically in $\mathbb{F}[\beta, \gamma]$ if and only if $\{f_1, \dots, f_n\} \subseteq \{t_1, \dots, t_d\}$ as sets. (The condition $d \ge 2$ is essential: for $d = 1$ with $t = (0)$, $f = (1)$, and $s = (1, 1)$, the empty transition product gives $F = (1 + \beta)(\gamma + 1) = G$ even though $f \not\subseteq t$, unless endpoint constraints $s_1 = t_1$ are adjoined.)
2. **Randomized evaluation soundness:** Because $\deg_{\mathrm{tot}}(F), \deg_{\mathrm{tot}}(G) \le 2(n + d - 1)$, when $d \ge 2$, $\{f_1, \dots, f_n\} \not\subseteq \{t_1, \dots, t_d\}$, and $(\beta, \gamma)$ are sampled uniformly at random from $\mathbb{F}^2$ after committing to $(f, s)$, the probability that $F(\beta, \gamma) = G(\beta, \gamma)$ is at most $\frac{2(n + d - 1)}{|\mathbb{F}|}$.

## Proof sketch

Work in the unique factorization domain $\mathbb{F}[\beta, \gamma]$. For any ordered pair $(u, v) \in \mathbb{F}^2$, the polynomial $\gamma(1 + \beta) + u + \beta v$ factors as $(1 + \beta)(\gamma + u)$ when $u = v$, and is irreducible in $\mathbb{F}[\beta, \gamma]$ (determining $(u, v)$ uniquely) when $u \neq v$. If $f \subseteq t$, sorting $f \cup t$ in the order of $t$ yields $n$ adjacent equal pairs matching $f_1, \dots, f_n$ and $d - 1$ distinct-transition pairs matching $(t_1, t_2), \dots, (t_{d-1}, t_d)$, so $G = F$. Conversely, suppose $F = G$ in $\mathbb{F}[\beta, \gamma]$ with $d \ge 2$. Since $t_1, \dots, t_d$ are distinct, $F$ contains $d - 1 \ge 1$ irreducible distinct-transition factors $\gamma(1 + \beta) + t_j + \beta t_{j+1}$, and unique factorization equates the multiset of distinct adjacent transitions in $s$ with $\{(t_j, t_{j+1}) : 1 \le j < d\}$ and the multiset of equal adjacent pairs in $s$ with $f$. Because every consecutive run of equal entries in $s$ must border at least one transition in $\{(t_j, t_{j+1})\}$ (as $d - 1 \ge 1$ transitions occur in $s$), every value occurring in $s$ — and hence every $f_i$ — belongs to $\{t_1, \dots, t_d\}$. Applying the Schwartz–Zippel lemma over $\mathbb{F}^2$ bounds the evaluation error by $2(n + d - 1) / |\mathbb{F}|$.

## Depends on

- [Plonkish custom gates and permutation copy constraints](plonkish-custom-gate-and-copy-constraints.md)
- [Product check over the Boolean hypercube with an auxiliary multilinear tree](../../plonkish-polynomial-iops/hypercube-product-check.md)
- [Multiset equality via randomized product fingerprints](../../offline-memory-checking-and-lasso/multiset-fingerprint.md)

## Proof depends on

- [Product check over the Boolean hypercube with an auxiliary multilinear tree](../../plonkish-polynomial-iops/hypercube-product-check.md)
- [Multiset equality via randomized product fingerprints](../../offline-memory-checking-and-lasso/multiset-fingerprint.md)

## Sources

- H. Hafezi, G. Anthoine, M. Campanelli, and D. Fiore, "SoK: Lookup Table Arguments", *Financial Cryptography and Data Security*, LNCS, Springer, 2027 (overview and formalization of Gabizon–Williamson Plookup) ([DOI 10.1007/978-3-032-36694-8_23](https://doi.org/10.1007/978-3-032-36694-8_23)).
- A. Zapico, V. Buterin, D. Khovratovich, M. Maller, A. Nitulescu, and M. Simkin, "Caulk: Lookup Arguments in Sublinear Time", *ACM CCS 2022*, ACM, 2022, Section 2 ([DOI 10.1145/3548606.3560646](https://doi.org/10.1145/3548606.3560646)).
- A. Zapico, A. Gabizon, D. Khovratovich, M. Maller, and C. Ràfols, "Baloo: Algebraic Lookup Arguments", *IACR Communications in Cryptology* 2(2), 2025, Section 2 ([DOI 10.62056/ae890l5vt](https://doi.org/10.62056/ae890l5vt)).
