# The two star queries of the polynomial encoding

For a polynomial input, take a binary relation $S_i$ for each monomial, a binary relation $R_j$ for each position $1\le j\le d$, and a binary relation $X$. The Boolean queries $\pi_s$ and $\pi_b$ displayed in §4.3 have a central variable $u$. For $t=s,b$ and each $i$, the query $\pi_t$ contains the loop $S_i(u,u)$ and this directed $S_i$-path, with its own variables, of length $c_{t,i}$:

$$
u\longrightarrow u^i_{c_{t,i}}\longrightarrow u^i_{c_{t,i}-1}\longrightarrow\cdots\longrightarrow u^i_1.
$$

Both queries also contain $R_j(u,y_j)\wedge X(y_j,z_j)$ for $1\le j\le d$. Only $\pi_b$ has $d$ additional arms $R_1(u,y'_j)\wedge X(y'_j,z'_j)$, with fresh variables. All variables are existentially quantified.

## Depends on

- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.3, the displays defining $\pi_s,\pi_b$ before Lemma 12.
