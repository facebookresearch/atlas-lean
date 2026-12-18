# Cyclic-shift multiplier pair with one inequality

Let $n \ge 3$ be an integer, and let $\Sigma$ be a finite relational schema with distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$ and an $n$-ary relation symbol $R$. Let $\sigma$ be the cyclic permutation of $\{1, \dots, n\}$ defined by $\sigma(i) = i + 1$ for $1 \le i < n$ and $\sigma(n) = 1$. For any $n$-tuple of terms $(t_1, \dots, t_n)$, write

$$
\mathrm{CYCLIQ}(t_1, \dots, t_n) = \bigwedge_{k=0}^{n-1} R(t_{\sigma^k(1)}, \dots, t_{\sigma^k(n)}),
$$

and let $\bar{\mathfrak{v}}$ denote the $(n - 1)$-tuple $(\mathfrak{v}, \dots, \mathfrak{v})$. Let $x_1, \dots, x_n, y_1, \dots, y_n$ be $2n$ pairwise distinct variables, and define the Boolean conjunctive queries

$$
\beta_s = \mathrm{CYCLIQ}(x_1, \dots, x_n) \wedge \mathrm{CYCLIQ}(y_1, \dots, y_n) \wedge \mathrm{CYCLIQ}(\mathfrak{v}, \bar{\mathfrak{v}}) \wedge \mathrm{CYCLIQ}(\mathfrak{m}, \bar{\mathfrak{v}})
$$

and

$$
\beta_b = \mathrm{CYCLIQ}(x_1, \dots, x_n) \wedge \mathrm{CYCLIQ}(y_1, \dots, y_n) \wedge x_1 \ne y_1.
$$

Then $\beta_s$ contains no inequalities, $\beta_b$ contains one inequality, and the pair $(\beta_s, \beta_b)$ [multiplies by](multiplier-pair-of-boolean-cqs.md) $\frac{(n + 1)^2}{2n}$.

## Depends on

- [Multiplier pair of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md)

## Proof depends on

- [Homomorphism count of a disjoint conjunction](homomorphism-count-of-disjoint-conjunction.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 3.1, construction of $\beta_s$ and $\beta_b$ (p. 7) and Lemma 5 (p. 8, proved via Definitions 6–7 and Lemmas 8–9 on pp. 8–9).
