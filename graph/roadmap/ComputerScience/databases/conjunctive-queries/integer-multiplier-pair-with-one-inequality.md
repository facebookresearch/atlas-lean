# Integer multiplier pair with one inequality

Let $c \ge 2$ be an integer, set $n = 2c - 1$ and $m = 2c$, and let $\Sigma_c$ be a finite relational schema with distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$ and four pairwise distinct relation symbols: $R$ of arity $n$, $P$ of arity $m$, and unary relation symbols $A$ and $B$. For $\ell \in \{n, m\}$, let $\sigma_\ell$ be the cyclic permutation $i \mapsto (i \bmod \ell) + 1$ of $\{1, \dots, \ell\}$, and let $\bar{\mathfrak{v}}_\ell$ denote the $(\ell - 1)$-tuple $(\mathfrak{v}, \dots, \mathfrak{v})$. Write

$$
\mathrm{CYCLIQ}(t_1, \dots, t_n) = \bigwedge_{k=0}^{n-1} R(t_{\sigma_n^k(1)}, \dots, t_{\sigma_n^k(n)}), \qquad
\mathrm{CYCLIQ}_U(t_1, \dots, t_m) = \bigwedge_{k=0}^{m-1} P(t_{\sigma_m^k(1)}, \dots, t_{\sigma_m^k(m)}) \wedge \bigwedge_{i=1}^{m} U(t_i)
$$

for $U \in \{A, B\}$. Over $2n$ pairwise distinct variables $x_1, \dots, x_n, y_1, \dots, y_n$ and $2m$ pairwise distinct variables $u_1, \dots, u_m, v_1, \dots, v_m$ disjoint from them, define

$$
\beta_s = \mathrm{CYCLIQ}(x_1, \dots, x_n) \wedge \mathrm{CYCLIQ}(y_1, \dots, y_n) \wedge \mathrm{CYCLIQ}(\mathfrak{v}, \bar{\mathfrak{v}}_n) \wedge \mathrm{CYCLIQ}(\mathfrak{m}, \bar{\mathfrak{v}}_n),
$$

$$
\beta_b = \mathrm{CYCLIQ}(x_1, \dots, x_n) \wedge \mathrm{CYCLIQ}(y_1, \dots, y_n) \wedge x_1 \ne y_1,
$$

$$
\gamma_s = \mathrm{CYCLIQ}_A(\mathfrak{m}, \bar{\mathfrak{v}}_m) \wedge B(\mathfrak{m}) \wedge \mathrm{CYCLIQ}_B(u_1, \dots, u_m) \wedge A(u_1),
$$

$$
\gamma_b = \mathrm{CYCLIQ}_A(v_1, \dots, v_m) \wedge B(v_1) \wedge \mathrm{CYCLIQ}_B(u_1, \dots, u_m).
$$

Then the disjoint conjunctions $\alpha_s = \beta_s \mathbin{\bar{\wedge}} \gamma_s$ (without inequalities) and $\alpha_b = \beta_b \mathbin{\bar{\wedge}} \gamma_b$ (with one inequality) [multiply by](multiplier-pair-of-boolean-cqs.md) $c$ over $\Sigma_c$.

## Depends on

- [Multiplier pair of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md)

## Proof depends on

- [Disjoint conjunction of multiplier pairs](disjoint-conjunction-of-multiplier-pairs.md)
- [Cyclic-shift multiplier pair with one inequality](cyclic-shift-multiplier-with-one-inequality.md)
- [Fine-tuning multiplier pair without inequalities](fine-tuning-multiplier-without-inequalities.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 3, concluding construction combining Lemmas 4, 5 and 10 (p. 11).
