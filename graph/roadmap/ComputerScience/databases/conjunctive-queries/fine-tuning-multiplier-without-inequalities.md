# Fine-tuning multiplier pair without inequalities

Let $m \ge 2$ be an integer, and let $\Sigma$ be a finite relational schema with distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$, an $m$-ary relation symbol $P$, and two distinct unary relation symbols $A$ and $B$. Let $\sigma$ be the cyclic permutation of $\{1, \dots, m\}$ defined by $\sigma(i) = i + 1$ for $1 \le i < m$ and $\sigma(m) = 1$. For a unary relation symbol $U \in \{A, B\}$ and an $m$-tuple of terms $(t_1, \dots, t_m)$, write

$$
\mathrm{CYCLIQ}_U(t_1, \dots, t_m) = \bigwedge_{k=0}^{m-1} P(t_{\sigma^k(1)}, \dots, t_{\sigma^k(m)}) \wedge \bigwedge_{i=1}^{m} U(t_i),
$$

and let $\bar{\mathfrak{v}}$ denote the $(m - 1)$-tuple $(\mathfrak{v}, \dots, \mathfrak{v})$. Let $x_1, \dots, x_m, y_1, \dots, y_m$ be $2m$ pairwise distinct variables, and define the inequality-free Boolean conjunctive queries

$$
\gamma_s = \mathrm{CYCLIQ}_A(\mathfrak{m}, \bar{\mathfrak{v}}) \wedge B(\mathfrak{m}) \wedge \mathrm{CYCLIQ}_B(x_1, \dots, x_m) \wedge A(x_1)
$$

and

$$
\gamma_b = \mathrm{CYCLIQ}_A(y_1, \dots, y_m) \wedge B(y_1) \wedge \mathrm{CYCLIQ}_B(x_1, \dots, x_m).
$$

Then the pair $(\gamma_s, \gamma_b)$ [multiplies by](multiplier-pair-of-boolean-cqs.md) $\frac{m - 1}{m}$.

## Depends on

- [Multiplier pair of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md)

## Proof depends on

- [Homomorphism count of a disjoint conjunction](homomorphism-count-of-disjoint-conjunction.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 3.2, construction of $\gamma_s$ and $\gamma_b$ and Lemma 10 (pp. 10–11).
