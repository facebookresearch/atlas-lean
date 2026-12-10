# The basic linear programming minion

An $n$-ary element of $\mathscr M_{\mathrm{BLP}}$, for $n\ge1$, is a rational probability vector: $b\in([0,1]\cap\mathbb Q)^n$ with $\sum_{i=1}^n b_i=1$. For $\pi:[n]\to[m]$, its minor is the pushforward distribution

$$
b^\pi_j=\sum_{i\, :\, \pi(i)=j}b_i\qquad(j\in[m]).
$$

Here $[n]=\{1,\ldots,n\}$ and an empty fiber has mass zero. Because the entries are nonnegative, a fiber has mass zero exactly when all its entries are zero.

## Depends on

- [Minions and their minor maps](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2, “Minions,” before Theorem 2.1.
