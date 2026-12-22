# Payne's inverse limit theorem for Berkovich analytifications

For any affine (or quasi-projective) $K$-variety $X$ over a complete non-Archimedean field $K$, the Berkovich analytification $X^{\mathrm{an}}$ is naturally homeomorphic to the inverse limit $\varprojlim_\iota \operatorname{Trop}(X, \iota)$ over all toric embeddings.

Let $(K, |\cdot|)$ be a complete non-Archimedean valued field and let $X$ be a separated scheme of finite type over $K$ admitting a closed immersion into a toric variety (in particular, any affine or quasi-projective $K$-variety). Consider the category $\mathcal{I}(X)$ of closed immersions $\iota : X \hookrightarrow Y_\Sigma$ into normal toric varieties $Y_\Sigma$ over $K$, with morphisms given by equivariant toric morphisms $Y_{\Sigma'} \to Y_\Sigma$ commuting with the embeddings of $X$ (equivalently, for affine $X$, all closed immersions $X \hookrightarrow \mathbb{A}_K^n$).

**Theorem (Payne).** The family of tropicalization maps $\operatorname{trop}_\iota : X^{\mathrm{an}} \to \operatorname{Trop}(X, \iota)$ induces a canonical homeomorphism

$$X^{\mathrm{an}} \xrightarrow{\;\sim\;} \varprojlim_{\iota \in \mathcal{I}(X)} \operatorname{Trop}(X, \iota).$$

Injectivity holds because any two distinct multiplicative seminorms on an affine chart differ on some regular function $f$, which can be adjoined as a new coordinate of an affine embedding; surjectivity and topological homeomorphism follow from properness of the tropicalization maps and compactness of closed Berkovich affinoid fibers.

## Depends on

- [Berkovich analytification of a scheme of locally finite type](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)

## Proof depends on

- [Non-emptiness and compactness of the Berkovich spectrum](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-spectrum-nonempty-compact-hausdorff.md)
- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)
- [Berkovich formulation of the Fundamental Theorem of Tropical Geometry](surjectivity-and-berkovich-fundamental-theorem.md)

## Sources

- Sam Payne, *Analytification is the limit of all tropicalizations*, Mathematical Research Letters 16 (2009), no. 3, 543–556 ([doi:10.4310/MRL.2009.v16.n3.a13](https://doi.org/10.4310/MRL.2009.v16.n3.a13)), Theorem 1.1 and Theorem 4.2, pp. 544 and 552–555.
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Section 4, Theorem 4.13, p. 142.
