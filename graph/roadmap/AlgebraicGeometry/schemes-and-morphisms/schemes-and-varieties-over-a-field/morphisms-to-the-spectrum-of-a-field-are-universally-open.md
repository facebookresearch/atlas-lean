# Morphisms to the spectrum of a field are universally open

Let $Y$ be an integral scheme whose underlying topological space is a single point, for
example $\operatorname{Spec} k$ for a field $k$. Then every morphism of schemes
$f \colon X \to Y$ is universally open: for every morphism of schemes $Y' \to Y$, the projection
$X \times_Y Y' \to Y'$ sends open sets to open sets. No finiteness condition on $f$ is needed.

Source: Mathlib, [`AlgebraicGeometry.instUniversallyOpenOfIsIntegralOfSubsingletonCarrierCarrierCommRingCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/UniversallyOpen.lean#L145 "AlgebraicGeometry.instUniversallyOpenOfIsIntegralOfSubsingletonCarrierCarrierCommRingCat").
