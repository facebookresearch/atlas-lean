# Fibres of the Joukowsky map

Let $J(z)=z+1/z$ for $z\in\mathbb C\setminus\{0\}$. Write $S=[-2,2]\subset\mathbb R\subset\mathbb C$ for the closed real segment. For $w\in\mathbb C$, let $d\in\mathbb C$ be any square root of $w^2-4$. The full set of preimages of $w$ is

$$
\{z\in\mathbb C\setminus\{0\}:J(z)=w\}=\left\{\frac{w+d}{2},\frac{w-d}{2}\right\}.
$$

If $w\notin S$, there are two distinct preimages, one of modulus less than one and the other of modulus greater than one. For real $-2<w<2$, both preimages are on the unit circle and have real part $w/2$. The fibre over $2$ consists only of $1$, and the fibre over $-2$ consists only of $-1$.

## Depends on

- [Joukowski map](../../../../../Physics/not-yet-classified/part-04/ideal-airfoil-models/joukowski.md): the map with parameter one, restricted to $z\ne 0$.
- [Unit circle in the plane](../../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md): the locus $|z|=1$.
- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md): the region $|z|<1$.

## Proof depends on

- [Existence of roots of arbitrary positive order](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/every-element-of-an-algebraically-closed-field-h/existence-of-roots-of-arbitrary-positive-order.md): a complex square root of $w^2-4$, including when it is zero.
- [Quadratic formula over a field](quadratic-formula-over-a-field.md): both solutions of $z^2-wz+1=0$, allowing a repeated root.
- [Joukowski map on the circle](../../../../../Physics/not-yet-classified/part-04/ideal-airfoil-models/joukowski-circle.md): $J(e^{i\theta})=2\cos\theta$ for real $\theta$.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Joukowsky Airfoil,” subsection “The Joukowsky map”](https://complex-analysis.com/content/joukowsky_airfoil.html#section1), the inverse-quadratic display and the fibre classification immediately following it.
