# Counting the variable arms of a monomial on a correct database

Let $D$ be a correct database and fix a monomial $T_i$. In the small polynomial star query retain only the variable arms, giving the query

$$
\pi'_s=\bigwedge_{j=1}^{d} \bigl(R_j(u,y_j)\wedge X(y_j,z_j)\bigr).
$$

The number of homomorphisms from $\pi'_s$ to $D$ that send $u$ to the monomial constant $a_i$ is $T_i(\Xi_D)$.

## Proof sketch

Fixing $u$ fixes each $y_j$: the $R_j$-edge goes to the constant for the numerical variable in position $j$ of $T_i$. Each $z_j$ may then be chosen independently among its $X$-neighbors. Repeated occurrences of a numerical variable still give separate choices.

## Expansion

The variable-arm calculation is not yet the coefficient calculation. Lemma 15 calls for $\pi_s(D)=P_s(\Xi_D)$ and $\pi_b(D)=\Xi_D(x_1)^dP_b(\Xi_D)$. The rays displayed in §4.3 have an initial $S_i$-edge followed by $c_{t,i}-1$ edges. Appendix A counts $c_{s,i}-1$ edges **in total** when proving $(***)$. A full polynomial-evaluation page needs a source-supported reconciliation of the two coefficient conventions.

## Depends on

- [The two star queries of the polynomial encoding](polynomial-query-stars.md)
- [Correct, slightly incorrect, and seriously incorrect arena databases](arena-databases.md)
- [The numerical valuation read from a database](database-valuation.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), Appendix A, equation $(**)$; §4.3 and Appendix A, equation $(***)$, for the separate coefficient count.
