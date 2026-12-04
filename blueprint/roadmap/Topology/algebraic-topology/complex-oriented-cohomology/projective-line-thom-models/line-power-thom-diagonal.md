# The actual Thom diagonal for a line power

The based Thom diagonal for the line-power quotient is

$$
\delta:\operatorname{Th}(\lambda^{\otimes r})\longrightarrow
\mathbb{CP}^\infty_+\wedge\operatorname{Th}(\lambda^{\otimes r}),
$$

sending a vector over $L$ to $(L,\text{that vector})$ and the collapsed sphere bundle to the basepoint. If $E$ is a homotopy-associative unital ring spectrum with product $\mu:E\wedge E\to E$, the action of a degree-$q$ base class $a$ on a degree-two Thom class $u$ is $\delta^*(a\boxtimes u)$. The ordered external product is the smash of their stable representing maps followed by $\Sigma^{q+2}\mu$.

## Proof sketch

The continuous map from the disk bundle sends (L,z) to the smash class (L,[L,z]). It sends every sphere-bundle vector to the basepoint and descends uniquely through the Thom quotient. For all integer q, represent a and u stably by Sigma-infinity CP^infinity_+ -> Sigma^q E and Sigma-infinity Th(lambda^r) -> Sigma^2 E; use the smash/suspension comparison and Sigma^(q+2)mu for their ordered external product. This retains the existing cohomology and smash-model prerequisites; it is not a point-set or negative-degree space-map formula.

## Depends on

- [dual line inverse character model](dual-line-inverse-character-model.md)
- [thom space](../thom-space.md)
- [smash product of based spaces](../../stable-homotopy-theory/smash-product-of-based-spaces.md)
- [homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [spectrum cohomology](../../stable-homotopy-theory/spectrum-cohomology.md)

## Proof depends on

- [compactly generated product preserves colimits](../../../compactness/compactly-generated-spaces/compactly-generated-product-preserves-colimits.md)

## Sources

- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked source](https://doi.org/10.1112/plms/s3-11.1.291), §2 p.296, disk/sphere Thom quotient and smash convention; the diagonal is the explicit quotient map on that model.
