# Translated generators over products of projective spaces and their line bundles

Let $Y$ be a product of projective spaces over a characteristic-zero field $k$ or the total space of an external tensor product of powers of their tautological line bundles, with translation group $G$ and section $s$ as in the translation data below. Let $i:Z\to Y$ be a morphism from a smooth quasi-projective $k$-scheme, transverse to $s$ and of pure codimension $c$. For a projective morphism $f:W\to Y$ from a smooth quasi-projective $k$-scheme, assign the generator $[f]$ the class $[Z\times_{g\cdot i,Y}W\to Z]$ in $\omega_*(Z)$, for a $k$-point $g$ in the dense open of transverse translates. The degree drops by $c$ and the class is independent of the good point $g$.

## Construction

The action map $\mu:G\times Z\to Y$, $(g,z)\mapsto g\cdot i(z)$, is smooth. Off the section, the orbit map is smooth by geometric transitivity in characteristic zero. On the section, the base action spans the tangent space to the section, and the differential of $g\cdot i$ surjects onto its normal quotient by transversality. Thus the two images span the tangent space of $Y$. The same smoothness holds after taking the product with the identity on a smooth quasi-projective $k$-scheme $C$.

For a projective morphism $f:W\to Y\times C$ from a smooth quasi-projective $W$, base change along $\mu\times\operatorname{id}_C$ gives a total space smooth over $W$. Generic smoothness of its projection to $G$ gives a dense open on which $(Z\times C)\times_{Y\times C}W$, taken along $(g\cdot i)\times\operatorname{id}_C$, is, over each irreducible component $W'\subset W$, empty or smooth of pure dimension $\dim W'-c$. It is projective over $Z\times C$. Intersect the opens for finitely many such maps. Since $G$ is an open in affine space and $k$ is infinite, the common open has dense $k$-points.

For $C=\operatorname{Spec}(k)$, join two distinct good points by their affine line and keep its open part $U$ consisting of good translates. The family over $U$ is smooth over $U$ and projective over $Z\times U$. Use a projective embedding relative to $Y$ for $f$ and close the resulting family in $\mathbb P^N_Z\times\mathbb P^1$. A projective resolution, an isomorphism over the smooth family over $U$, preserves the two fibres and yields a projective map to $Z\times\mathbb P^1$. The double-point relation with one smooth special component identifies the two fibre classes over $Z$.

## Depends on

- [Translation data on products of projective spaces and their line bundles](projective-space-translation-datum.md)
- [Double-point algebraic cobordism](../double-point-algebraic-cobordism.md)

## Sources

- Levine–Pandharipande, “Algebraic cobordism revisited,” [*Inventiones mathematicae* 176 (2009), 63–130](https://doi.org/10.1007/s00222-008-0160-8). The [journal-form author copy](https://people.math.ethz.ch/~rahul/acrj.pdf), Lemma 6.1 and (6.1)–(6.3), pp. 27–29, gives the moving proof; § 6.3, pp. 30–31, applies it to these two families. The smooth-fibre relation is in § 0.1, (0.1), and § 0.3, p. 4.
