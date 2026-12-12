# Newton polygon slopes and characteristic roots of a polynomial recurrence

Let $d \ge 1$ and let $P_0,\ldots,P_d \in \mathbb{C}[n]$, with $P_0P_d \ne 0$. For each nonzero $P_i$, write $\delta_i = \deg P_i$ and let $a_i$ be its leading coefficient. Form the upper Newton polygon from the points $(i,\delta_i)$: its edges are the upper supporting segments of their convex hull.

For an edge $E$ of slope $-\kappa$, define its edge characteristic polynomial by

$$
C_E(z)=\sum_{(i,\delta_i)\in E} a_i z^i.
$$

The possible factorial exponents of formal solutions of

$$
\sum_{i=0}^{d} P_i(n)u(n+i)=0
$$

are exactly the rational numbers $\kappa$ obtained from these edge slopes. For a fixed edge, the possible nonzero exponential bases are the nonzero roots $\omega$ of $C_E$. Counting roots with multiplicity after removing the common power of $z$ from each edge polynomial, the total over all edges is $d$.

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Sources

- G. D. Birkhoff, "Formal theory of irregular linear difference equations," *Acta Mathematica* 54 (1930), 205–246, §2, pp. 210–213, <https://doi.org/10.1007/BF02547522>.
