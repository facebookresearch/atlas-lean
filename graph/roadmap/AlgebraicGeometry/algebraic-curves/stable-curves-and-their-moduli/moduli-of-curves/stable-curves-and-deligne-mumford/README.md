# Stable curves and the Deligne–Mumford compactification

Prestable and stable $n$-marked nodal curves, the numerical stability condition $2g - 2 + n > 0$ and its necessity via infinite automorphism groups, finiteness of dual graphs, the smooth proper Deligne–Mumford stack $\overline{\mathcal{M}}_{g,n}$ of dimension $3g - 3 + n$, deformation theory, forgetful and boundary clutching morphisms, normal-crossings stratification, coarse moduli projectivity, low-genus base cases ($\overline{\mathcal{M}}_{0,3}, \overline{\mathcal{M}}_{0,4}, \overline{\mathcal{M}}_{0,5}, \overline{\mathcal{M}}_{1,1}$), orbifold Euler characteristics, cotangent line bundles, the Hodge bundle, and the extended Torelli morphism.

For pinned foundational definitions in Mathlib, see [`ProjectiveSpectrum.basicOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean#L52) and [`CategoryTheory.IsStack`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/IsStack.lean).

## Pages

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Finite automorphism and ampleness criterion for stable curves](finite-automorphism-criterion-for-stable-curves.md)
- [Failure of Deligne–Mumford representability without $2g - 2 + n > 0$](instability-and-infinite-automorphism-groups.md)
- [Dual graph assignment and finiteness of stable graphs of type $(g, n)$](dual-graph-finiteness-and-bounds.md)
- [Deformation theory and dimension $3g - 3 + n$ of $\overline{\mathcal{M}}_{g,n}$](deformation-theory-and-virtual-dimension-of-mbar-gn.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)
- [Relative dualizing sheaf on the universal stable curve](dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$](cotangent-line-bundles-on-mbar-gn.md)
- [Normal bundle and self-intersection of boundary clutching morphisms](excess-and-normal-bundle-of-boundary-clutching.md)
- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](hodge-bundle-on-mbar-gn.md)
- [Coarse moduli space $\overline{M}_{g,n}$ and Knudsen–Mumford projectivity](coarse-moduli-space-and-projectivity.md)
- [Explicit structure of $\overline{\mathcal{M}}_{0,3}$, $\overline{\mathcal{M}}_{0,4}$, and $\overline{\mathcal{M}}_{0,5}$](genus-zero-base-cases-mbar-0-3-0-4-0-5.md)
- [Keel's iterative blowup construction and Chow ring of $\overline{\mathcal{M}}_{0,n}$](keel-blowup-construction-of-mbar-0-n.md)
- [Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$](genus-one-moduli-stack-mbar-1-1.md)
- [Virtual Euler characteristic of the open moduli stack](virtual-euler-characteristic-of-open-moduli.md)
- [Harer's one-face cell sum for $\mathcal M_{g,1}$](one-face-orbicell-sum.md)
- [The Harer–Zagier polynomial as a Gaussian matrix moment](harer-zagier-gaussian-moment.md)
- [Forgetting a mark multiplies the orbifold Euler characteristic](forgetful-orbifold-euler-recurrence.md)
- [Harer–Zagier formula for smooth marked curves](harer-zagier-euler-formula.md)
- [Compatibility of forgetful and boundary clutching morphisms](stabilization-and-gluing-compatibility-for-forgetful-maps.md)
- [Extended Torelli morphism $\overline{\mathcal{M}}_g \to \overline{\mathcal{A}}_g$ and Hodge bundle identification](torelli-morphism-and-hodge-bundle-pullback.md)
- [Kollár’s finite cover carrying a moduli family](kollar-finite-family-cover.md)
- [Kollár’s determinant ampleness criterion for complete moduli](kollar-determinant-ampleness-criterion.md)
- [Cornalba–Harris ampleness criterion for Hodge–boundary classes](cornalba-harris-hodge-boundary-ampleness.md)

## Reading the Euler characteristic calculation

The [Gaussian moment](harer-zagier-gaussian-moment.md) counts all rooted
one-face maps, but the [orbicell sum](one-face-orbicell-sum.md) uses only
maps with every vertex of valence at least three. The missing counting step
is to determine the multiplicities of pruning leaves and suppressing
vertices of valence two, including the choices of root on edges that disappear.

The [forgetful fibration](forgetful-orbifold-euler-recurrence.md) then passes
from one mark to more marks, or back to no marks in genus at least two.

For $\mathcal M_{1,1}$, see the [Harer–Zagier formula](harer-zagier-euler-formula.md)
and the [stabilizers of one-pointed genus-one curves](genus-one-moduli-stack-mbar-1-1.md).
