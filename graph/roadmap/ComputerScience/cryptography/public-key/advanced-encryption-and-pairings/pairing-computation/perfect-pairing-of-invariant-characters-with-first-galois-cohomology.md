# Perfect pairing of invariant characters with first Galois cohomology

**Lemma (Bruin, Lemma 2.1).** Let $k$ be a finite field with $q$ elements, $\bar k$ an algebraic closure, and $G_k=\operatorname{Gal}(\bar k/k)$ with $q$-power Frobenius $\sigma$. Let $M$ be a finite discrete $G_k$-module annihilated by $q-1$. Write $M^\vee(k)$ for the group of $G_k$-equivariant homomorphisms $M\to\bar k^\times$. Then the pairing

$$
M^\vee(k)\times H^1(G_k,M)\longrightarrow k^\times,\qquad (a,[c])\longmapsto a(c(\sigma))
$$

is perfect: each factor maps isomorphically to the group of homomorphisms from the other factor to $k^\times$. Here $[c]$ is the continuous cohomology class of a $1$-cocycle $c$.

Since $(q-1)M=0$, every character takes values in $k^\times$. Equivariance then says exactly that the character factors through $M/(\sigma-1)M$. Under Frobenius evaluation, the pairing is character evaluation on that quotient.

## Depends on

- [Abelian group of homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/hom-group-abelian.md)

## Proof depends on

- [Frobenius evaluation in first Galois cohomology](frobenius-evaluation-in-first-galois-cohomology.md)

## Sources

- P. Bruin, “The Tate pairing for Abelian varieties over finite fields”, *Journal de Théorie des Nombres de Bordeaux* 23(2):323–328, 2011, doi:10.5802/jtnb.764; [author’s version](https://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf), §2, Lemma 2.1 and its proof.
