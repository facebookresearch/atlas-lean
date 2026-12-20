# The natural map into the product of the quotients by congruences with trivial intersection is a subdirect embedding

Let $A$ be an [algebra](algebras-of-a-finite-type.md) of a finite type and $(\theta_i)_{i \in I}$ a family of [congruences](congruences-of-an-algebra.md) of $A$ whose intersection is the identity relation $\{(a, a) : a \in A\}$, where the intersection of the empty family is $A \times A$. Then the map

$$
\nu \colon A \to \prod_{i \in I} A/\theta_i, \qquad \nu(a)(i) = a/\theta_i \quad (i \in I),
$$

into the [direct product](direct-products-of-algebras.md) of the [quotient algebras](quotient-algebras.md) $A/\theta_i$ is an injective homomorphism whose image is a [subdirect product](subdirect-products-of-algebras.md) of the family $(A/\theta_i)_{i \in I}$. Here a *homomorphism* from $A$ to an algebra $B$ of the same type is a map $\alpha \colon A \to B$ with $\alpha(\omega^A(a_1, \dots, a_n)) = \omega^B(\alpha(a_1), \dots, \alpha(a_n))$ for every operation symbol $\omega$ of arity $n$ and all $a_1, \dots, a_n \in A$.

## Remarks

Burris and Sankappanavar state that, for congruences $\theta_i$ ($i \in I$) of $A$ whose intersection is the identity relation, the natural homomorphism from $A$ to the product of the $A/\theta_i$ is a subdirect embedding; their proof notes that the kernel of the $i$th natural map is $\theta_i$, so that the map is an embedding, and that each natural map is surjective (Burris and Sankappanavar, Chapter II, §8, Lemma 8.2, p. 57, with Theorem 7.15, p. 56). They call an embedding subdirect when its image is a subdirect product (Definition 8.1, p. 57), and define homomorphisms as maps that commute with the operations (Chapter II, §6, Definition 6.1, pp. 42–43).

The page adds the convention that the intersection of the empty family is $A \times A$.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Congruences of an algebra](congruences-of-an-algebra.md)
- [Quotient algebras](quotient-algebras.md)
- [Direct products of algebras](direct-products-of-algebras.md)
- [Subdirect products of algebras](subdirect-products-of-algebras.md)

## Proof depends on

None.

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §6, Definition 6.1, pp. 42–43, §7, Theorem 7.15, p. 56, and §8, Definition 8.1 and Lemma 8.2 with its proof, p. 57.
