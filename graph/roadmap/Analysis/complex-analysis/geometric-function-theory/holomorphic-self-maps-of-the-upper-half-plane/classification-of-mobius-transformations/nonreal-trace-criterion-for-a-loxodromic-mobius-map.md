# Nonreal trace criterion for a loxodromic Möbius map

Let $T$ be a nonidentity Möbius transformation on $\mathbb C\cup\{\infty\}$. Represent it by a complex matrix $A=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ normalized by $ad-bc=1$, and set $\tau=a+d$. Use the classification in which *loxodromic* means that a Möbius change of coordinates takes $T$ to $w\mapsto kw$ for some $k\ne0$ with $k\notin\mathbb R_{>0}$ and $|k|\ne1$. Then

$$
T\text{ is loxodromic}\quad\Longleftrightarrow\quad \operatorname{Im}\tau\ne0.
$$

## Depends on

- [Projectivity and projective linear group](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md): an invertible matrix acts projectively, and nonzero scalar multiples give the same map.

## Proof depends on

- [Multipliers do not depend on the normalizing map](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-multiplier-iff.md): once a multiplier exists for an ordered pair of distinct fixed points, every Möbius change of coordinates sending that pair to zero and infinity yields the same multiplier.
- [Strictly hyperbolic Möbius transformations by trace and determinant](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-strictly-hyperbolic-iff-trace-sq-div.md): the positive real multiplier case has squared trace divided by determinant greater than four.
- [Elliptic Möbius transformations by trace](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-elliptic-iff-trace-sq-div-det.md): the nonidentity unit-modulus multiplier case has squared trace divided by determinant in the interval $[0,4)$.
- [Parabolic Möbius transformations have zero discriminant](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-parabolic-iff-discr-eq-zero.md): zero discriminant detects the remaining one-fixed-point case for a nonidentity map.
- [Multiplication normal form for two distinct fixed points](multiplication-normal-form-for-two-distinct-fixed-points.md): a nonidentity Möbius map with two distinct fixed points is conjugate to multiplication by a complex constant.

## Expansion

The [multiplication normal form](multiplication-normal-form-for-two-distinct-fixed-points.md) supplies the conjugate map for the two-fixed-point case. It remains to derive the relation between its multiplier and the trace of a determinant-one representative, and to use that relation to prove the criterion in both directions.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Linear Fractional Transformations,” subsection “Classification of Möbius Transformations”](https://complex-analysis.com/content/linear_fractional_transformations.html#section4), item 1, multiplier description in the loxodromic case, and item 3, “Classification using the trace,” last entry.
