# The degree of a morphism of curves does not change under extension of the base field

Let $k$ be a field with algebraic closure $\bar k$, and let $C_1$ and $C_2$ be smooth projective geometrically irreducible curves over $k$ with function fields $k(C_1)$ and $k(C_2)$. For $i = 1, 2$ let
$\bar k(C_i)$ be the function field of the curve over $\bar k$ that is obtained from $C_i$ by extension of the base field. Let $\varphi \colon C_1 \to C_2$ be a morphism over $k$ that is not constant on
the points over $\bar k$, and let $\varphi^*$ be composition with $\varphi$ on functions. Then

$$
[k(C_1) : \varphi^* k(C_2)] = [\bar k(C_1) : \varphi^* \bar k(C_2)] < \infty .
$$

So the degree of $\varphi$ can be computed with the function fields over $k$ or with those over $\bar k$.

## Depends on

- [Every field has an algebraic closure](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Smooth morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Nonconstant morphisms of smooth projective curves are surjective with a finite extension of function fields](nonconstant-morphisms-of-smooth-projective-curves.md)

## Proof depends on

- [Nonconstant morphisms of smooth projective curves are surjective with a finite extension of function fields](nonconstant-morphisms-of-smooth-projective-curves.md), for the finiteness over the
  algebraic closure
- [Smooth schemes over a field are reduced](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md), for the curves over the algebraic closure

## Expansion

A good expansion adds a page for the fact that $\bar k(C)$ is the field of fractions of $\bar k \otimes_k k(C)$ for a geometrically integral curve $C$, and the behaviour of the separable degree.

## Sources

- The result is derived here.
