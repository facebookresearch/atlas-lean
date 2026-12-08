# Kauffman bracket span inequality and alternating equality

For any connected link diagram $D$ with $c$ crossings, the $A$-breadth of $\langle D \rangle_A$ is at most $4c$, with equality whenever $D$ is reduced, connected, and alternating, and strict inequality whenever $D$ is prime and non-alternating.

For a nonzero Laurent polynomial $P(x) = \sum_{m} a_m x^m$, define its *span* (or *breadth*) by $\operatorname{span}_x P = \max\{m : a_m \ne 0\} - \min\{m : a_m \ne 0\}$. Let $D$ be a connected link diagram with $c = c(D) \ge 0$ crossings and Kauffman states $\mathbf{0}, \mathbf{1}$.

1. **Extreme-degree bounds:** The highest and lowest $A$-exponents occurring in the state sum for $\langle D \rangle_A$ satisfy

$$
\max\deg_A \langle D \rangle_A \le c + 2 k(\mathbf{0}) - 2, \qquad \min\deg_A \langle D \rangle_A \ge -c - 2 k(\mathbf{1}) + 2.
$$

Equality holds in the upper bound if $D$ is $A$-adequate (the leading coefficient is $(-1)^{k(\mathbf{0})-1} = \pm 1$), and in the lower bound if $D$ is $B$-adequate (the lowest coefficient is $(-1)^{k(\mathbf{1})-1} = \pm 1$).
2. **General span bound:** By dual-graph Euler characteristic on $S^2$, $k(\mathbf{0}) + k(\mathbf{1}) \le c + 2$, with equality when $D$ is connected and alternating (and strict inequality when $D$ is prime and non-alternating). Consequently,

$$
\operatorname{span}_A \langle D \rangle_A \le 4c, \qquad \operatorname{span}_t V_L(t) \le c,
$$

where $L$ is the link represented by $D$.
3. **Reduced alternating equality:** If $D$ is connected, reduced, and alternating, then $\operatorname{span}_A \langle D \rangle_A = 4c$ and $\operatorname{span}_t V_L(t) = c$. If $D$ is prime and non-alternating, then $\operatorname{span}_t V_L(t) < c$.

## Depends on

- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)
- [Jones polynomial of an oriented link](jones-polynomial.md)
- [Reduced alternating diagrams and adequate link diagrams](reduced-alternating-diagram-and-adequate-states.md)

## Proof depends on

- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)
- [Reduced alternating diagrams and adequate link diagrams](reduced-alternating-diagram-and-adequate-states.md)

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Theorem 2.10, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- K. Murasugi, *Jones polynomials and classical conjectures in knot theory*, Topology 26 (1987), no. 2, 187-194, Theorem A, [doi:10.1016/0040-9383(87)90058-9](https://doi.org/10.1016/0040-9383(87)90058-9).
- M. B. Thistlethwaite, *A spanning tree expansion of the Jones polynomial*, Topology 26 (1987), no. 3, 297-309, Theorem 1, [doi:10.1016/0040-9383(87)90003-6](https://doi.org/10.1016/0040-9383(87)90003-6).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 5, Lemma 5.4 and Theorem 5.10, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
