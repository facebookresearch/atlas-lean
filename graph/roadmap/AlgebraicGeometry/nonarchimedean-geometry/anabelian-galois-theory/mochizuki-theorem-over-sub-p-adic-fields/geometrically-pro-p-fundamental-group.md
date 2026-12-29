# Geometrically pro-$p$ étale fundamental group

Let $k$ be a field with separable closure $k_s$ and absolute Galois group $G_k$, let $X$ be a
quasi-compact, quasi-separated, geometrically connected scheme over $k$, let $\bar x$ be a geometric point
of $X_{k_s}$, and let $p$ be a prime. Write $\Pi_X = \pi_1^{\mathrm{\acute{e}t}}(X, \bar x)$ and
$\Delta_X = \pi_1^{\mathrm{\acute{e}t}}(X_{k_s}, \bar x)$, so that there is an exact sequence
$1 \to \Delta_X \to \Pi_X \to G_k \to 1$.

Let $R$ be the intersection of the open normal subgroups of $\Delta_X$ whose index is a power of $p$. The
**maximal pro-$p$ quotient** of $\Delta_X$ is $\Delta_X^{(p)} = \Delta_X / R$. It is a pro-$p$ group, and
every continuous homomorphism from $\Delta_X$ to a pro-$p$ group factors through it. Every automorphism of
the topological group $\Delta_X$ maps $R$ onto itself; so $R$ is normal in $\Pi_X$, and the
**geometrically pro-$p$ étale fundamental group** of $X$ over $k$ is

$$\Pi_X^{(p)} = \Pi_X / R, \qquad 1 \longrightarrow \Delta_X^{(p)} \longrightarrow \Pi_X^{(p)} \longrightarrow G_k \longrightarrow 1,$$

where the sequence is exact. Only the geometric part is made pro-$p$: the quotient $G_k$ is kept whole.

## Depends on

- [Homotopy exact sequence for the étale fundamental group](../homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Pro-$p$ group](../../../../GroupTheory/profinite-and-topological-groups/free-pro-p-groups/is-pro-p.md)

## Expansion

A good expansion starts by checking the definition against the source at the locator below, in particular that only the geometric part of the group is
replaced by its maximal pro-$p$ quotient. It then has pages for the maximal pro-$p$ quotient of a profinite group with its universal property, and for
the quotient of an extension by a characteristic subgroup of its kernel.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem A (pp. 320–321), for the use of this quotient (not read; unverified).
