# Automorphisms of a power of an elliptic curve without complex multiplication

Every automorphism of a power of an elliptic curve whose endomorphism ring is $\mathbb{Z}$ is an integer matrix followed by a translation.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with geometric endomorphism ring $\operatorname{End}_{\overline{\mathbb Q}} E \simeq \mathbb{Z}$ and $n \ge 1$. Every automorphism of the complex variety $E^n$, as a variety without extra structure, has the form $\vec x \mapsto A\vec x + \vec b$ for some $A \in \mathrm{GL}_n(\mathbb{Z})$ and $\vec b \in E^n(\mathbb{C})$; so $\operatorname{Aut} E^n = \mathrm{GL}_n(\mathbb{Z}) \ltimes E^n(\mathbb{C})$.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)

## Proof depends on

- [Morphisms of abelian schemes preserving zero are homomorphisms](../../abelian-varieties/homomorphisms-of-abelian-schemes.md)

## Expansion

Poonen uses this fact in §3 without proof. Translating by the image of the origin reduces to automorphisms preserving zero; the linked rigidity consequence makes these group homomorphisms. Link the identification of the endomorphism ring of the product with the matrix ring, by taking components along the factor injections and projections. Over $\mathbb Q$ the same argument gives translations by $E^n(\mathbb Q)$, not all its complex points.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Section 3 (stated there without proof).
