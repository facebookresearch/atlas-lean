# The ground arena for the query encoding

For a polynomial input with $m$ monomials and $n$ numerical variables, use constants $a,a_1,\ldots,a_m,b_1,\ldots,b_n,\mathfrak m,\mathfrak v$. The ground query $\mathrm{Arena}$ has the following facts:

- $R_j(a_i,b_k)$ if the variable in position $j$ of $T_i$ is $x_k$;
- $S_h(a_i,a_i)$ for every $h,i$, and $S_i(a_i,a), S_i(a,a)$ for every $i$;
- $E(\mathfrak m,\mathfrak m)$ and the edges of the directed $E$-cycle through $\mathfrak v,a,a_1,\ldots,a_m,b_1,\ldots,b_n$, in that order and back to $\mathfrak v$.

Write $D_{\mathrm{Arena}}$ for the canonical structure of this ground query. Its signature $\Sigma_0$ consists of the $R_j,S_i$ and $E$; the encoding adds the binary relation $X$ to obtain $\Sigma$. Since the query has no variables, its count is $1$ if all its facts hold in $D$, and $0$ otherwise.

## Depends on

- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §§4.3–4.4 (schema and $\mathrm{Arena}_\pi$) and §4.6 ($\mathrm{Arena}_\delta$).
