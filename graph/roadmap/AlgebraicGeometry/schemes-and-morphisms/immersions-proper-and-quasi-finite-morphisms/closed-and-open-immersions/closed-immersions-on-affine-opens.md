# Testing a closed immersion on affine opens

Let $f:X\to Y$ be a morphism of schemes. The following conditions are equivalent:

1. $f$ is a [closed immersion](closed-immersion-of-schemes.md).
2. For every affine open $V\subseteq Y$, the inverse image $f^{-1}(V)$ is an affine open of $X$, and the ring homomorphism $\mathcal O_Y(V)\to\mathcal O_X(f^{-1}(V))$ given by $f$ is surjective.

## Sources

- Mathlib, [`AlgebraicGeometry.isClosedImmersion_iff_isAffineHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean#L361-L363 "AlgebraicGeometry.isClosedImmersion_iff_isAffineHom"), where the condition on inverse images is [`AlgebraicGeometry.IsAffineHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Affine.lean#L46-L47 "AlgebraicGeometry.IsAffineHom").
