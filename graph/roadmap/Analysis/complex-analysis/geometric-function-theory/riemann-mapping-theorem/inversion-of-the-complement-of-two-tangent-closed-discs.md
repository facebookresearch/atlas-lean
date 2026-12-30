# Inversion maps the complement of two tangent closed discs onto a punctured strip

Let $U=\{z\in\mathbb C:|z-i|>1,\ |z+i|>1\}$ be the complement of the two closed discs of radius one centred at $i$ and $-i$, and let

$$
S=\{w\in\mathbb C:|\operatorname{Im}w|<\tfrac12\}.
$$

Then $0\notin U$, and $z\mapsto1/z$ is a bijection of $U$ onto the punctured strip $S\setminus\{0\}$, whose inverse is again $w\mapsto1/w$. Explicitly, a nonzero $z$ lies in $U$ exactly when $|\operatorname{Im}(1/z)|<\tfrac12$.

## Depends on

- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md)
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): $|z\mp i|^2=|z|^2\mp2\operatorname{Im}z+1$, so $z\in U$ exactly when $|z|^2>2|\operatorname{Im}z|$.
- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md): the case $a=d=0$, $b=c=1$: $z\mapsto1/z$ is a bijection of $\mathbb C\setminus\{0\}$ onto itself and is its own inverse.

## Expansion

- Formalize the bijection, derived here.

## Sources

- Derived here.
