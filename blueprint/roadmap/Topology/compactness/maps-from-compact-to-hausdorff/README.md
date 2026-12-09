# Maps from a compact space to a Hausdorff space

For a compact space $X$ and a Hausdorff space $Y$, a function $f:X\to Y$ is a homeomorphism exactly when it is continuous and bijective.

## Idea

To test continuity of the inverse, start with a closed subset of $X$. It is compact. Its image stays compact under $f$ and is closed because $Y$ is Hausdorff. Surjectivity without injectivity gives a quotient map instead.

The Hausdorff hypothesis cannot just be dropped. Give $D=\{0,1\}$ the discrete topology and $I=\{0,1\}$ the indiscrete topology. The identity $D\to I$ is bijective and continuous: the only open sets of $I$ are $\varnothing$ and $I$. Its inverse is not continuous, since the preimage of the open singleton $\{0\}$ of $D$ is not open in $I$. Both spaces are finite and compact, but that singleton in $I$ is compact without being closed.

## Statements

- [Homeomorphism criterion](homeomorphism-criterion.md) concerns the given map and its inverse.
- [Closed-map theorem](closed-map.md) uses neither injectivity nor surjectivity.
- [Quotient-map theorem](quotient-map.md) needs surjectivity but not injectivity.

## Background

- [Compact subsets](../../general-topology/compactness/compact-subsets/README.md)
