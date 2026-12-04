# Based smash preserves closed inclusions

For a closed inclusion $i:A\hookrightarrow B$ of based CGWH spaces and a based CGWH space $C$, the induced map $A\wedge C\to B\wedge C$ is a closed topological embedding. With compatible group actions it is equivariant.

## Proof sketch

Use the trivial-group instance of the smash construction for its CGWH quotient topology. The compactly generated product of the closed inclusion with $C$ is the corresponding closed subspace of $B\times C$. Form the smash products by collapsing their closed coordinate wedges. The image in $B\wedge C$ is represented by $(A\times C)\cup(B\times\{*\})$, a closed subset of $B\times C$ saturated for the collapse relation. The collapse of a closed subset is a closed quotient map: the saturation of a closed set is itself or its union with the collapsed subset. Restricting that quotient to the displayed closed saturated set gives exactly the quotient topology on $A\wedge C$. This proves the closed embedding.

## Depends on

- [Compactly generated weak Hausdorff spaces](../../../../based-spaces-and-maps/homotopy-products-and-retracts/compactly-generated-weak-hausdorff-space.md)

## Proof depends on

- [Normal fixed points of a based smash product](normal-fixed-based-smash.md)

## Sources

- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5 §§1–2 pp. 39–41, closed diagonal, closed pushouts, closed sequential unions and exponential correspondence.
