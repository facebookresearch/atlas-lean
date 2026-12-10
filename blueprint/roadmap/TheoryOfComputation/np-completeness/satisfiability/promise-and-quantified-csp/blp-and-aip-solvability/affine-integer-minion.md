# The affine integer minion

For $n\ge1$, the $n$-ary elements of $\mathscr M_{\mathrm{AIP}}$ are the vectors $z\in\mathbb Z^n$ with $\sum_{i=1}^n z_i=1$. For a map $\pi:[n]\to[m]$, where $[n]=\{1,\ldots,n\}$, the minor is the vector with entries

$$
z^\pi_j=\sum_{i\, :\, \pi(i)=j}z_i\qquad(j\in[m]).
$$

Thus identifying coordinates adds their coefficients, and an unused coordinate gets zero. Grouping a finite sum by fibers preserves the total of one; grouping twice gives the same sums as grouping along the composite map. No sign condition is imposed.

## Depends on

- [Minions and their minor maps](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2, “Minions,” before Theorem 2.1.
