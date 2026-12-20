# Birkhoff’s subdirect representation theorem

Let $A$ be an [algebra](algebras-of-a-finite-type.md) of a finite type with at least two elements. Then $A$ is isomorphic to a [subdirect product](subdirect-products-of-algebras.md) of a family of [subdirectly irreducible](subdirectly-irreducible-algebras.md) algebras, each of which is a homomorphic image of $A$.

Here a *homomorphism* from $A$ to an algebra $B$ of the same type is a map $\alpha \colon A \to B$ with $\alpha(\omega^A(a_1, \dots, a_n)) = \omega^B(\alpha(a_1), \dots, \alpha(a_n))$ for every operation symbol $\omega$ of arity $n$ and all $a_1, \dots, a_n \in A$; an *isomorphism* is a bijective homomorphism; and $B$ is a *homomorphic image* of $A$ when some homomorphism maps $A$ onto $B$.

## Remarks

The source's claims beyond the statement above. Burris and Sankappanavar state, as a theorem of Birkhoff, that each algebra is, up to isomorphism, a subdirect product of subdirectly irreducible homomorphic images of itself (Burris and Sankappanavar, Chapter II, §8, Theorem 8.6, p. 58). Their proof, for an algebra with more than one element, chooses for each pair $a \neq b$ by Zorn's lemma a congruence $\theta_{a,b}$ maximal among those not containing $(a, b)$; the join of $\theta_{a,b}$ with the principal congruence of $(a, b)$ is then the least congruence that strictly contains $\theta_{a,b}$, so that $A/\theta_{a,b}$ is subdirectly irreducible by the Correspondence Theorem and their Theorem 8.4, and the intersection of all $\theta_{a,b}$ is the identity relation, so that Lemma 8.2 embeds $A$ subdirectly into the product of the $A/\theta_{a,b}$ (p. 59). They count one-element algebras as subdirectly irreducible (Chapter II, §8, Definition 8.3 and Theorem 8.4, p. 57), and a homomorphic image of $A$ is the image of a surjective homomorphism (Chapter II, §6, Definition 6.1, pp. 42–43). The page adds that $A$ has at least two elements, since a subdirectly irreducible algebra here has at least two elements.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Subdirect products of algebras](subdirect-products-of-algebras.md)
- [Subdirectly irreducible algebras](subdirectly-irreducible-algebras.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Principal congruences](principal-congruences.md)
- [The congruences of a quotient algebra correspond to the congruences above its kernel](correspondence-theorem-for-congruences.md)
- [The natural map into the product of the quotients by congruences with trivial intersection is a subdirect embedding](natural-map-into-a-product-of-quotients.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §6, Definition 6.1, pp. 42–43, and §8, Definition 8.3 and Theorem 8.4, p. 57, and Theorem 8.6, p. 58, with its proof, p. 59.
