# Continuous maps from a scheme to a totally disconnected space

Let $U$ be a scheme and $T$ a totally disconnected topological space. Write $\pi_0(U)$ for
the set of connected components of the underlying space $|U|$, with the quotient topology
for the map $q \colon |U| \to \pi_0(U)$ sending a point to its component. The value of the
[presheaf of continuous maps](continuous-map-presheaf.md) at $U$ is in bijection with the
continuous maps $\pi_0(U) \to T$:

$$C(U,T) \simeq C(\pi_0(U),T).$$

The bijection sends $f$ to the unique continuous map $\bar f$ with $\bar f \circ q = f$.

Source: Mathlib, [`AlgebraicGeometry.continuousMapPresheafEquivOfTotallyDisconnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/ConstantSheaf.lean#L88).
