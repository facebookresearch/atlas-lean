# Alternating words in the tame involution and affine maps

Let $K$ be a field of characteristic different from $2$, let $A = \mathrm{Aff}_3(K)$, let $N \ge 3$, and let $\theta_N = (\pi \beta)^N \pi (\pi \beta)^{-N}$ be the [tame involution](proper-intermediate-subgroup.md) of Edo and Lewis. Let $C \le A$ be the group of the [affine maps commuting with $\pi$ and $\beta$](affine-maps-commuting-with-the-swap-and-the-triangular-map.md).

If $r \ge 1$ and $\alpha_1, \dots, \alpha_{r-1} \in A \setminus C$, then the polynomial map

$$
\theta_N\, \alpha_1\, \theta_N\, \alpha_2\, \theta_N \cdots \alpha_{r-1}\, \theta_N ,
$$

with $r$ factors $\theta_N$, is not affine. In particular (the case $r = 1$) $\theta_N \notin A$.

## Depends on

- [A proper subgroup between the affine and tame groups in three variables](proper-intermediate-subgroup.md), for the group $A$, the maps $\pi$, $\beta$, $\theta_N$ and composition of polynomial maps.
- [Affine maps commuting with the swap and the triangular map](affine-maps-commuting-with-the-swap-and-the-triangular-map.md)

## Proof depends on

- [The maximum coordinate degree is invariant under affine changes at both ends](../../polynomial-maps-between-affine-spaces/degree-under-affine-changes-at-both-ends.md), applied to the second coordinate after the two affine changes.

## Expansion

A good expansion first compares the statement with Corollary 4 of the paper of Edo and Lewis, which controls the second coordinate of such a word, up to affine changes at both ends, by a condition on the monomials that occur in it, and checks where the argument needs $2$ to be invertible (the proof of Proposition 14, pp. 13–15). It then gives pages for:

- the class $\mathcal P^*$ of polynomials with restricted support (§3.1, p. 5), and the fact that it contains no polynomial of degree at most one;
- the substitutions that preserve this class (Theorem 3, pp. 7–8).

## Sources

- E. Edo and D. Lewis, [*The affine automorphism group of $\mathbb A^3$ is not a maximal subgroup of the tame automorphism group*](https://doi.org/10.1307/mmj/1441116658), Michigan Math. J. 64 (2015), no. 3, 555–568, Theorem 3 and Corollary 4, pp. 7–8, and the proof of Corollary 8, p. 9, in the numbering of arXiv:1410.0901v1 (not read; unverified).
