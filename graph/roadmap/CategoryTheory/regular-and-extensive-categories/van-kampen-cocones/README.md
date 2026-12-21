# Van Kampen cocones

Let $c$ be a cocone on a diagram $F:J\to C$. It is van Kampen if the following test holds for every diagram $G:J\to C$, cocone $d$ on $G$, natural transformation $u:G\to F$ whose naturality squares are pullbacks, and arrow $v$ from the vertex of $d$ to that of $c$ commuting with the cocone legs. The cocone $d$ is colimiting if and only if for every object $j$ of $J$ the square formed by $u_j$, $v$ and the two legs at $j$ is a pullback.

## Idea

The test works in both directions: it tells when gluing survives a change of base, but also when a proposed gluing diagram really came from such a change.

## Statements

- [Van Kampen cocones](statement.md) — `CategoryTheory.IsVanKampenColimit`.
