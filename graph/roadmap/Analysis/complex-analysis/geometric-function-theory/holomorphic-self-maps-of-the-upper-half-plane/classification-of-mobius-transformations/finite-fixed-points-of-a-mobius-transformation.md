# Finite fixed points of a Möbius transformation

Write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. Let $T$ be the Möbius transformation of $\widehat{\mathbb C}$ represented by complex coefficients $a,b,c,d$ with $ad-bc\ne0$, so $T(z)=(az+b)/(cz+d)$ wherever the denominator is nonzero and $T(z)=\infty$ at a finite pole. A **finite** point $z\in\mathbb C$ is fixed by $T$, meaning $T(z)=z$, if and only if

$$
cz^2+(d-a)z-b=0.
$$

## Depends on

- [Projectivity and projective linear group](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md): an invertible matrix acts projectively, and nonzero scalar multiples give the same map.

## Proof depends on

- [Map of projective spaces induced by a semilinear map](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/map-of-projective-spaces-induced-by-a-semilinear-map.md): the matrix sends the line through $(z,1)$ to the line through $(az+b,cz+d)$.
- [The projective line is the one-point compactification](../../../../../Geometry/affine-and-projective-geometry/the-projective-line-as-a-line-with-a-point-at-in/homeomorph-projectivization.md): a finite point corresponds to $[z:1]$, whereas a zero denominator gives the point at infinity.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Linear Fractional Transformations,” subsection “Classification of Möbius Transformations”](https://complex-analysis.com/content/linear_fractional_transformations.html#section4), opening three displays, from the fixed-point equation to the quadratic.
