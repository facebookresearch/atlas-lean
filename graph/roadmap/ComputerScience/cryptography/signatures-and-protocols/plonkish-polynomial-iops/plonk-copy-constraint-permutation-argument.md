# PLONK copy-constraint permutation argument soundness

Randomly tagging wire values with their domain coordinates and permuted coordinates reduces $k$-column copy-constraint verification over $H$ to a single univariate grand-product check with soundness error at most $k n / |\mathbb{F}|$.

Let $\mathbb{F}$ be a finite field, $H = \langle \omega \rangle \subset \mathbb{F}^\times$ of order $n \ge 1$, and $k \ge 1$ with pairwise disjoint cosets $k_1 H, \dots, k_k H \subset \mathbb{F}^\times$. Let $\sigma$ be a permutation of $H \times \{1, \dots, k\}$ encoded by polynomials $S_{\sigma_1}, \dots, S_{\sigma_k} \in \mathbb{F}_{<n}[X]$ mapping $(h, j)$ to $k_{j'} h'$ when $\sigma(h, j) = (h', j')$. Given committed polynomials $w_1, \dots, w_k \in \mathbb{F}_{<n}[X]$ and independent uniform challenges $\beta, \gamma \leftarrow \mathbb{F}$, define

$$
f_{\beta, \gamma}(X) = \prod_{j=1}^k \bigl(w_j(X) + \beta k_j X + \gamma\bigr), \qquad g_{\beta, \gamma}(X) = \prod_{j=1}^k \bigl(w_j(X) + \beta S_{\sigma_j}(X) + \gamma\bigr).
$$

**Theorem.**

1. If $w_j(h) = w_{j'}(h')$ whenever $\sigma(h, j) = (h', j')$, then

$$
\prod_{h \in H} f_{\beta, \gamma}(h) = \prod_{h \in H} g_{\beta, \gamma}(h)
$$

holds for every $(\beta, \gamma) \in \mathbb{F}^2$.
2. Conversely, if there exists $(h, j) \in H \times \{1, \dots, k\}$ with $w_j(h) \ne w_{j'}(h')$ where $(h', j') = \sigma(h, j)$, then

$$
\Pr_{\beta, \gamma \leftarrow \mathbb{F}}\left[\prod_{h \in H} f_{\beta, \gamma}(h) = \prod_{h \in H} g_{\beta, \gamma}(h)\right] \le \frac{k n}{|\mathbb{F}|}.
$$

3. For any fixed $w_1, \dots, w_k$ and $\beta \in \mathbb{F}$, the denominator non-vanishing hypothesis $g_{\beta, \gamma}(h) \ne 0$ for all $h \in H$ required to apply the univariate grand-product check fails with probability at most $k n / |\mathbb{F}|$ over uniform $\gamma \leftarrow \mathbb{F}$ (by a union bound over the $k n$ affine factors in $g_{\beta, \gamma}$).

## Proof sketch

View both products as polynomials $F(B, \Gamma) = \prod_{(h, j)} (\Gamma + k_j h B + w_j(h))$ and $G(B, \Gamma) = \prod_{(h, j)} (\Gamma + S_{\sigma_j}(h) B + w_j(h))$ of total degree $k n$ in $\mathbb{F}[B, \Gamma]$. By unique factorization in $\mathbb{F}[B, \Gamma]$, $F$ and $G$ are identical as polynomials if and only if the multisets of linear factors $\{(k_j h, w_j(h))\}$ and $\{(S_{\sigma_j}(h), w_j(h))\}$ coincide. Because the $k n$ identifiers $k_j h$ are pairwise distinct and permuted bijectively by $\sigma$, the linear factor with $B$-coefficient $k_{j'} h'$ has constant term $w_{j'}(h')$ in $F$ and $w_j(h)$ in $G$ (where $\sigma(h, j) = (h', j')$). Thus $F \equiv G$ holds if and only if all copy constraints hold. Whenever any constraint fails, $F - G$ is a nonzero polynomial of total degree at most $k n$, so by the Schwartz–Zippel lemma it vanishes at a uniform $(\beta, \gamma) \in \mathbb{F}^2$ with probability at most $k n / |\mathbb{F}|$.

## Depends on

- [Univariate PLONK arithmetization over a multiplicative subgroup](univariate-plonk-arithmetization.md)
- [Univariate grand-product check over a multiplicative subgroup](univariate-grand-product-argument.md)
- [Compiling polynomial IOPs with polynomial commitments into succinct arguments](piop-compilation.md)

## Proof depends on

- [Univariate PLONK arithmetization over a multiplicative subgroup](univariate-plonk-arithmetization.md)
- [Univariate grand-product check over a multiplicative subgroup](univariate-grand-product-argument.md)

## Sources

- S. Bayer and J. Groth, "Efficient Zero-Knowledge Argument for Correctness of a Shuffle", *EUROCRYPT 2012*, LNCS 7237, Section 5 ([DOI 10.1007/978-3-642-29011-4_17](https://doi.org/10.1007/978-3-642-29011-4_17)).
- B. Chen, B. Bünz, D. Boneh, and Z. Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", *EUROCRYPT 2023*, LNCS 14005, Sections 2 and 3.3 ([DOI 10.1007/978-3-031-30617-4_17](https://doi.org/10.1007/978-3-031-30617-4_17)).
