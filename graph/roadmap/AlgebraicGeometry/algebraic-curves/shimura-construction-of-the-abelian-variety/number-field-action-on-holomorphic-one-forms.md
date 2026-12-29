# Holomorphic $1$-forms of an abelian variety over $\mathbb{Q}$ with an action of a number field

Let $A'$ be an [abelian variety](../../abelian-varieties/abelian-schemes/abelian-scheme.md) over $\mathbb{Q}$, with $\mathrm{End}(A')$ the ring of
[endomorphisms](../../abelian-varieties/homomorphisms-of-abelian-schemes.md) of $A'_{\mathbb{C}}$, let $K$ be a subfield of $\mathbb{C}$ of finite
degree over $\mathbb{Q}$ and $I$ the set of its embeddings into $\mathbb{C}$, and let
$\theta' \colon K \to \mathrm{End}(A') \otimes \mathbb{Q}$ be a ring homomorphism with $\theta'(1) = \mathrm{id}_{A'}$ such that every
element of $\theta'(K) \cap \mathrm{End}(A')$ is defined over $\mathbb{Q}$. Then the representation $a \mapsto \delta\theta'(a)$ of $K$
on the space $D_{A'}$ of [holomorphic $1$-forms](forms-and-differentials-at-the-origin.md) of $A'_{\mathbb{C}}$ is a multiple
of the regular representation of $K$ over $\mathbb{Q}$: there are an integer $m \ge 0$, the multiplicity, and a basis
$\{w_{\sigma j} \mid \sigma \in I,\ 1 \le j \le m\}$ of $D_{A'}$ over $\mathbb{C}$ with

$$\delta\theta'(a)(w_{\sigma j}) = a^\sigma w_{\sigma j} \qquad (a \in K).$$

In particular $\dim A' = m\,[K : \mathbb{Q}]$.

## Depends on

- [Abelian scheme](../../abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../abelian-varieties/homomorphisms-of-abelian-schemes.md)
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](forms-and-differentials-at-the-origin.md)
- [Extension of pullback to rational endomorphisms](pullback-and-composition.md)
- [Degree of the field extension $K/\mathbb{Q}$](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [The conjugates $(a^\sigma)_{\sigma\in I}$ of an element of $K$](../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/the-canonical-embedding-into-complex-coordinates/simultaneous-evaluation-at-all-embeddings.md)

## Proof depends on

- [Identification of holomorphic $1$-forms with the dual tangent space](invariant-forms-and-evaluation.md)
- [Adjointness and composition of pullbacks](pullback-and-composition.md)
- [The cotangent space at the identity and the duality with the tangent space](../../abelian-varieties/flatness-and-etaleness-criteria-steps/tangent-space-at-the-identity.md)
- [Flat base change of the conormal module of an ideal](../../../RingTheory/algebras-and-differentials/conormal-modules-and-cotangent-complexes/flat-base-change-for-conormal-modules/flat-cotangent-base-change-equiv.md)
- [Dimension of the tangent space at a rational point of a smooth scheme](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/tangent-spaces-of-schemes/rank-tangent-space-of-smooth-of-relative.md)
- [Fractions in the localization of a module](../../../Algebra/modules/module-localization.md)
- [Localization of a module as extension of scalars](../../../Algebra/not-yet-classified/localization-colimits/localized-module-functor-iso-extend-scal.md)
- [The localization map $x \mapsto 1 \otimes x$ under this identification](../../../Algebra/not-yet-classified/localization-colimits/localized-module-iso-extend-scalars-app-2.md)
- [Separability of algebraic extensions of a perfect field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)
- [The splitting $\mathbb{C} \otimes_{\mathbb{Q}} K \cong \mathbb{C}^I$, $c \otimes a \mapsto (c a^\sigma)_\sigma$](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/sep-closed-alg-equiv.md)
- [Distributivity of the tensor product over direct sums](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [Number of embeddings of $K$ into $\mathbb{C}$](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/alg-hom-card-eq-finrank-of-is-sep-closed.md)

## Expansion

This node is still to be broken down. A good expansion states and links:

- the $\mathbb{Q}$-structure $D_{A'} = \mathbb{C} \otimes_{\mathbb{Q}} D_{A', \mathbb{Q}}$ given by the $1$-forms defined over $\mathbb{Q}$, which is
  stable under $\delta\beta$ for every endomorphism $\beta$ defined over $\mathbb{Q}$;
- for each $a \in K$, the existence of an integer $n \ne 0$ with $n\theta'(a) \in \theta'(K) \cap \mathrm{End}(A')$,
  and the $K$-vector space structure of finite dimension $m$ on $D_{A', \mathbb{Q}}$ given by $\delta\theta'$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 527, proof of Theorem 1 (the basis $\{w_{\sigma j} \mid \sigma \in I, 1 \leqq j \leqq m\}$ with
  $\delta\theta'(a)(w_{\sigma j}) = a^\sigma w_{\sigma j}$).
- K. A. Ribet, *Abelian varieties over $\mathbb{Q}$ and modular forms*, in Algebra and Topology 1992, Korea Advanced
  Institute of Science and Technology, Taejŏn, 1992, pp. 53–79; read in the author's version: §2, p. 2 (the field acts
  on the Lie algebra over $\mathbb{Q}$, so its degree divides the dimension).
