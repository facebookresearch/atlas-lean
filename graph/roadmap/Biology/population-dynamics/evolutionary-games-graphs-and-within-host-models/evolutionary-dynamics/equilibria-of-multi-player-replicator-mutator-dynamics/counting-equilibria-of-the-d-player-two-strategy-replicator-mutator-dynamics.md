# Descartes' rule of signs for the interior equilibria of the replicator–mutator dynamics

**Setting.** Let $d \ge 1$, let $q$ be a real number and let $(a_k)$ and $(b_k)$ be real payoff sequences, with $f_1$ and $f_2$ the average payoffs of $a$ and $b$ in a $d$-player two-strategy game. The interior equilibria are the zeros $x \in (0, 1)$ of the [replicator–mutator field](../replicator-mutator-field-2.md)

$$q\bigl[(1-x)f_2(x) - x f_1(x)\bigr] + x(1-x)\bigl(f_1(x) - f_2(x)\bigr).$$

Let $P = q(1+X)(XA - B) - X(A - B)$ be the [equilibrium polynomial](../equilibrium-poly.md), where $A = \sum_{k=0}^{d-1} a_k \binom{d-1}{k} X^k$ and $B = \sum_{k=0}^{d-1} b_k \binom{d-1}{k} X^k$.

**Theorem.** Suppose $P \ne 0$. The number of sign changes of the coefficients of $P$, zero coefficients disregarded, is the number of positive roots of $P$ counted with multiplicity plus an even number, and the number of interior equilibria is at most the number of positive roots of $P$ counted with multiplicity.

## Sources

- Manh Hong Duong and The Anh Han, "On equilibrium properties of the replicator–mutator equation in deterministic and random games", arXiv:1904.09805 (2019), Lemma 2.5 (numbering of arXiv:1904.09805v2), <https://doi.org/10.48550/arXiv.1904.09805>. Published version: Dynamic Games and Applications 10 (2019) 641–663, <https://doi.org/10.1007/s13235-019-00338-8>. The source states the rule for $d \ge 2$ and $0 \le q \le 1/2$; the statement for $d \ge 1$ and every real $q$, and the bound on the interior equilibria, are derived here.
