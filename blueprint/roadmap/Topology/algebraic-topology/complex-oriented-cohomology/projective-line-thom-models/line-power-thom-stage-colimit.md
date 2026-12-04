# The line-power Thom spaces form the actual weak colimit

For every $r\ge1$,

$$
\operatorname{Th}(\lambda_\infty^{\otimes r})\cong
\operatorname*{colim}_n\operatorname{Th}(\lambda_n^{\otimes r})
$$

in compactly generated spaces. When $r=1$, the finite projective homeomorphisms commute with the coordinate inclusions and give a based homeomorphism to $P(V_\infty\oplus\mathbb C e_*)$, based at $e_*$. The infinite-base Thom space uses the disk/sphere quotient, without a local-compactness assertion about the infinite total bundle.

## Proof sketch

The associated disk and sphere bundles are circle coequalizers of S_n times the compact disk or circle. Categorical products preserve colimits; the locally compact factor comparison identifies these products with the ordinary source products. Thus the associated bundle construction and the disk/sphere quotient commute with the stage colimit. For r=1 the map [v,phi(v)] is compatible with the inclusion which adds a zero coordinate in v and leaves the last coordinate fixed. The resulting target is the projective weak colimit with the fixed additional base line e_star.

## Depends on

- [dual line inverse character model](dual-line-inverse-character-model.md)
- [finite dual line thom projective homeomorphism](finite-dual-line-thom-projective-homeomorphism.md)
- [compactly generated colimits](../../../compactness/compactly-generated-spaces/compactly-generated-colimits.md)

## Proof depends on

- [locally compact factor k product](../../../compactness/compactly-generated-spaces/locally-compact-factor-k-product.md)
- [compactly generated product preserves colimits](../../../compactness/compactly-generated-spaces/compactly-generated-product-preserves-colimits.md)

## Sources

- R.M.Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik22(1971)545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Theorem3.7(b) p.551 and Theorem4.5 p.553, product/smash preservation of colimits; Theorem5.1(c) p.554.
- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked source](https://doi.org/10.1112/plms/s3-11.1.291), Proposition4.3 p.304, compatible finite coordinate homeomorphisms; extension here is by the explicitly specified weak colimit.
