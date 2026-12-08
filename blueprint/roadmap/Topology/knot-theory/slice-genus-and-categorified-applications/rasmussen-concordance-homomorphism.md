# Smooth knot concordance group and the Rasmussen homomorphism

Half of Rasmussen's invariant descends to a surjective group homomorphism $s/2 : \mathcal{C} \to \mathbb{Z}$ from the smooth knot concordance group to the integers.

Two oriented smooth knots $K_0, K_1 \subset S^3$ are *smoothly concordant* if $K_0 \# (-\overline{K_1})$ is smoothly slice (equivalently, $K_0$ and $K_1$ cobound a smoothly properly embedded annulus in $S^3 \times [0, 1]$), where $-\overline{K_1}$ denotes the reversed mirror image. Smooth concordance classes of oriented knots form an abelian group $\mathcal{C}$ under connected sum, with identity $[U]$ and inverse $-[K] = [-\overline{K}]$.

**Theorem (Rasmussen 2010, Theorem 1 and Section 3.2).** The map

$$
\frac{s}{2} : \mathcal{C} \longrightarrow \mathbb{Z}, \qquad [K] \longmapsto \frac{s(K)}{2}
$$

is a well-defined surjective group homomorphism. Well-definedness follows because $s(K) \in 2\mathbb{Z}$ and smoothly concordant knots satisfy $s(K_0) = s(K_1)$; the homomorphism property follows from connected-sum additivity $s(K_1 \# K_2) = s(K_1) + s(K_2)$ and mirror symmetry $s(-\overline{K}) = -s(K)$; and surjectivity follows from $s(T_{2,3}) / 2 = 1$.

## Depends on

- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Additivity of Rasmussen's s-invariant under connected sum](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-connected-sum-additivity.md)
- [Mirror symmetry of Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-mirror-symmetry.md)

## Proof depends on

- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Additivity of Rasmussen's s-invariant under connected sum](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-connected-sum-additivity.md)
- [Mirror symmetry of Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-mirror-symmetry.md)
- [Rasmussen's s-invariant for positive knot diagrams](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-positive-diagrams.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Theorem 1 and Section 3.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
