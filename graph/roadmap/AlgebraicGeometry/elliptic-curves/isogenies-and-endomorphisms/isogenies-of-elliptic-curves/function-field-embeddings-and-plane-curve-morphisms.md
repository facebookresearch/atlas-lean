# Function-field embeddings and morphisms of smooth projective plane curves

Let $C$ and $D$ be smooth, geometrically irreducible projective plane curves over a perfect
field $k$. Write $k(C)$ and $k(D)$ for their fields of rational functions.

Each $k$-embedding $\theta\colon k(D)\hookrightarrow k(C)$ is the pullback of a unique
nonconstant morphism $u\colon C\to D$ over $k$. In other words, the condition on $u$ is

$$
\theta(f)=f\circ u\qquad\text{for every }f\in k(D).
$$

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Integral variety over a field](../../../varieties-and-projective-geometry/rational-maps-and-birational-maps/birational-maps-and-the-cremona-group/variety.md)
- [Projective morphism to an affine scheme](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-projective-hom.md)
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [The base field map to the function field](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/base-to-function-field.md)

## Proof depends on

- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)

## Expansion

Separate the construction of a dominant rational map with prescribed pullback
(Galbraith, Theorem 5.5.27) from its extension across the points of a nonsingular curve
with projective target (Galbraith, Lemma 7.3.6). Include the uniqueness of a map determined
on a nonempty open set (Galbraith, Theorem 5.5.6).

## Sources

- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf), BookSurge
  (2006), Chapter I, §4, pp. 35 and 38 for the conventions, proof of Proposition 4.18, p. 40,
  and Proposition 4.23 and the paragraph following it, p. 41.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012),
  extended and corrected version 2.0 (numbering of that version):
  [Chapter 5](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch5.pdf), §5.1, opening paragraph,
  Theorem 5.5.6, Definition 5.5.23 and Theorems 5.5.24 and 5.5.27;
  [Chapter 7](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch7.pdf), Lemma 7.3.6.
