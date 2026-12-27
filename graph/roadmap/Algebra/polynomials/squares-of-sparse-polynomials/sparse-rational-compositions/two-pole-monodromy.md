# Müller’s alternatives for a Laurent polynomial with two poles

Let $k$ be algebraically closed of characteristic zero. Suppose $h(x)=p(x)/x^e$ with $p\in k[x]$, $p(0)\ne0$ and integers $d=\deg p>e>0$. Assume $h$ has no decomposition into two rational functions of degrees greater than one. Let $G$ be the Galois group of

$$
p(T)-h(x)T^e
$$

over $k(h(x))$, acting on its $d$ roots. This action is primitive. Some element has exactly two orbits on the roots under iteration, of sizes $n$ and $d-n$ with $0<n<d$, and at least one of the following holds:

- $G$ contains the alternating group $A_d$.
- $d=m^2$ for an integer $m>1$, and $n=ma$ for a positive integer $a$ with $\gcd(m,a)=1$. In a labeling of the roots by pairs from $\{1,\ldots,m\}^2$, the group is $(S_m\times S_m)\rtimes C_2$, with independent permutations of the two coordinates and the order-two group swapping coordinates. A point stabilizer is conjugate to $(S_{m-1}\times S_{m-1})\rtimes C_2$.
- $d\le64$.

Here $S_j$ denotes the symmetric group on $j$ letters.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [Galois group of a polynomial](../../../../FieldTheory/galois-theory/finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/galois-group-of-a-polynomial.md)
- [Primitive actions](../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/primitive-action.md)
- [Orbit of a point](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Alternating group](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Permutational wreath product](../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/permutational-wreath-product.md)

## Proof depends on

- [Irreducibility of the reduced relation polynomial](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/irreducible-relation.md)
- [Lüroth’s theorem](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/luroth-theorem.md)
- [Primitivity and maximal point stabilizers](../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/maximal-point-stabilizer.md)
- [Puiseux’s theorem](../../../../FieldTheory/extensions-and-closure/algebraic-closures/puiseux-s-theorem/puiseux-theorem.md)

## Expansion

Separate the action on the roots and the permutation at the two poles from the classification of possible groups. Include the point stabilizer in the product action, not just the abstract group.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, §2, Lemma 2.3, p. 183, and the permutation actions used in §5.2, p. 200.
