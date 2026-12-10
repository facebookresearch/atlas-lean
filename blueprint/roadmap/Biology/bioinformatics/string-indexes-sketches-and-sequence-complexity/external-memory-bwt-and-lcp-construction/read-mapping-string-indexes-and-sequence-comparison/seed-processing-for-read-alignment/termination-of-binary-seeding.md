# Termination of binary seeding

This page concerns binary seeding, a divide-and-conquer way to compute seeds for a whole query with a full-text index of the reference. It splits the query at the midpoint of an interval and recurses on the parts left uncovered. The question is whether this recursion always stops.

**Setting.** Let $Q$ be the query and $R$ the reference, and let $\Sigma_Q$ and $\Sigma_R$ be the sets of characters of $Q$ and $R$. We assume that every character of $Q$ occurs in $R$: $\Sigma_Q \subseteq \Sigma_R$. A seed is a triple $(q, r, l)$ with $q, r \in \mathbb{N}_0$ and $l \in \mathbb{N}$ (so $l \ge 1$), stating that the query $Q$ on $[q, q + l)$ equals the reference $R$ on $[r, r + l)$. The reference index $I_R$ is a full-text index of $R$ (such as an FMD-index) that, for a string $s$ with set of occurrence positions $O_{R,s}$ in $R$ and a character $c$, returns in $O(1)$ the occurrence sets of $cs$ (backward extension) and of $sc$ (forward extension), with each set represented implicitly. For a seed set $S$ let $S.\mathrm{begin} = \min\{q\}$ and $S.\mathrm{end} = \max\{q + l\}$ over its seeds $(q, r, l)$. For a query position $p$, the procedure MAXIMALLY-SPANNING$(I_R, Q, p)$ of [Maximal extensions give maximally spanning seeds](maximal-extensions-give-maximally-spanning-seeds.md) returns a non-empty set of seeds, each of which covers $p$, that is, has $q \le p < q + l$.

**Binary seeding.** Starting from the whole query interval $[b, e)$, compute the maximally spanning seeds at the midpoint $p = \lfloor (b + e)/2 \rfloor$, which cover $[S.\mathrm{begin}, S.\mathrm{end})$, and recurse on the non-empty left and right remainders $[b, S.\mathrm{begin})$ and $[S.\mathrm{end}, e)$.

**Theorem.** Binary seeding terminates for every query $Q$ and reference index $I_R$.

## Depends on

- [FM-index backward search](../../../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/backward-search.md)
- [Maximal extensions give maximally spanning seeds](maximal-extensions-give-maximally-spanning-seeds.md)

## Proof depends on

- [Maximal extensions give maximally spanning seeds](maximal-extensions-give-maximally-spanning-seeds.md)

## Expansion

Every seed returned at the midpoint $p$ has length at least $1$ and contains $p$, so $S.\mathrm{begin} \le p < S.\mathrm{end}$; the two remainders therefore have total length strictly less than $e - b$, and the recursion depth is bounded by the query length.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", Nature Communications 10 (2019) 1939, Methods, "Seeding", Corollary 2, <https://doi.org/10.1038/s41467-019-09977-2> (PMC6486643).
