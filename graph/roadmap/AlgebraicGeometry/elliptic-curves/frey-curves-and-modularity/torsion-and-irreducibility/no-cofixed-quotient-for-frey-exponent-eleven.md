# No cofixed quotient for Frey exponent eleven

Let $(a,b,c,p)$ be a Frey package with $p=11$, and let $E$ be its rational Frey curve. Write $V=E[11](\overline{\mathbb Q})$ for the points of $E(\overline{\mathbb Q})$ killed by $11$. The group $G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ acts on the coordinates of affine points and fixes the point at infinity.

There is no nonzero proper $G$-stable $\mathbb F_{11}$-subspace $L$ of $V$ such that $G$ acts trivially on $V/L$.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Rational Frey curve](../frey-curves/frey-curve.md)
- [Galois action on torsion points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Cofixed quotients and inertia on Frey torsion](frey-torsion-and-cofixed-lines.md)

## Proof depends on

- [No Frey package at exponent eleven](no-frey-package-at-exponent-eleven.md)

## Sources

- [ATLAS, *FreyCurve.lean* (2026), `FreyPackage` and `FreyPackage.freyCurve`, lines 77–90 and 104–109][atlasLean696b1189] supplies the package and rational model conventions. See also [the integral and rational models](../trace-modularity-and-lifting/normalized-fermat-solutions-and-frey-curves.md).
- The quotient convention follows [ATLAS, *Cofixed quotients and inertia on Frey torsion*, second paragraph](frey-torsion-and-cofixed-lines.md).
- Anthropic, [FreyPackage.frey_no_cofixed_eleven](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_frey_no_cofixed_eleven.lean#L13).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).

[atlasLean696b1189]: https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/AlgebraicGeometry/EllipticCurve/FreyCurve.lean#L77-L109
