# Line-power Thom cells are shifted by two dimensions

Put $T_j=\operatorname{Th}(\lambda_j^{\otimes r})$ for $r\ge1$ and $T_{-1}=*$. Then $T_j$ is obtained from $T_{j-1}$ by one cell of real dimension $2j+2$, and $T_j/T_{j-1}\cong S^{2j+2}$. Its attaching model is the product pair

$$
\bigl(D^{2j}\times D^2,\ (\partial D^{2j}\times D^2)\cup(D^{2j}\times S^1)\bigr),
$$

with the complex fiber orientation. The compatible colimit gives the Thom filtration over $\mathbb{CP}^\infty$.

## Proof sketch

Use the characteristic-disk unit frame to pull the disk/sphere bundle back to D^(2j)×(D^2,S^1). Over its boundary glue by the specified line-power attaching map into the previous bundle. This is the actual total disk-bundle quotient: at each finite stage the compact source maps onto the Hausdorff bundle, so the resulting surjection is a quotient map. Collapsing the fiber sphere gives the Thom pushout, and collapsing the previous Thom stage gives the displayed product boundary quotient, which is S^(2j+2). For j=0 the boundary of D^0 is empty and the cell is D^2/S^1.

## Depends on

- [dual line inverse character model](dual-line-inverse-character-model.md)
- [projective characteristic disk line trivialization](projective-characteristic-disk-line-trivialization.md)
- [thom space](../thom-space.md)

## Proof depends on

- [line power thom stage colimit](line-power-thom-stage-colimit.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press2002; checked author book edition. — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Example0.6 p.7, cell pushouts and characteristic disks.
- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked source](https://doi.org/10.1112/plms/s3-11.1.291), §2 p.296, source Thom quotient/cell-shift construction. The nonregular projective-cell case is verified by the displayed pullback disk, not an unverified triviality-over-cell-closure claim.
