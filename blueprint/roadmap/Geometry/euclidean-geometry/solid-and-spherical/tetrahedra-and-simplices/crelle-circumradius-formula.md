# Crelle's formula for the circumradius of a tetrahedron

Let $p_0, p_1, p_2, p_3 \in \mathbb{R}^3$ be affinely independent, the vertices of a tetrahedron with volume $V > 0$ and circumradius $R$ (the radius of the sphere through the four vertices). Let $a = \lVert p_0 - p_1 \rVert$, $b = \lVert p_0 - p_2 \rVert$, $c = \lVert p_0 - p_3 \rVert$ be the lengths of the three edges at $p_0$ and $A = \lVert p_2 - p_3 \rVert$, $B = \lVert p_1 - p_3 \rVert$, $C = \lVert p_1 - p_2 \rVert$ those of the opposite edges. Then the product

$$
\Pi = (aA + bB + cC)(aA + bB - cC)(aA - bB + cC)(-aA + bB + cC)
$$

is positive and

$$
24\, V R = \sqrt{\Pi} .
$$

The products $aA$, $bB$, $cC$ of opposite edges thus form the sides of a nondegenerate triangle, whose area is $\tfrac14\sqrt{\Pi}$ by Heron's formula, so the formula says $6VR$ equals that area.

The formula follows from the Cayley–Menger formulas for the circumradius and the volume and the polynomial identity $\det D = -\Pi$ for the $4 \times 4$ matrix $D$ of squared distances.

## Depends on

None. The statement uses only the edge lengths, the volume and the circumradius of a tetrahedron; the Cayley–Menger results enter only the proof.

## Proof depends on

- [Circumradius of a simplex from its edge lengths](../simplex-volumes-and-cayley-menger/cayley-menger-circumradius.md): $R^2 = -\det D / (2\operatorname{CM})$, where $D$ is the matrix of squared edge lengths.
- [Cayley–Menger formula for the volume of a simplex](../simplex-volumes-and-cayley-menger/cayley-menger-volume-formula.md): $\operatorname{CM} = 288\, V^2$ for $n = 3$.

## Sources

- Historical attribution, as cited by the Wikipedia article below and not inspected here: A. L. Crelle, *Einige Bemerkungen über die dreiseitige Pyramide*, in *Sammlung mathematischer Aufsätze und Bemerkungen* 1, Maurer, Berlin, 1821, pp. 105–132.
- Wikipedia, *Tetrahedron*, revision 1387680485 (25 November 2026), section "Circumradius": $R = \sqrt{(aA+bB+cC)(aA+bB-cC)(aA-bB+cC)(-aA+bB+cC)}/(24V)$, with $a, b, c$ the edges at a vertex and $A, B, C$ the opposite edges.
