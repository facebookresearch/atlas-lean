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
- [Tangent space at the origin of an abelian variety over $\mathbb{Q}$ and of its complexification](one-forms-and-hecke-operators-steps/one-forms-of-an-abelian-variety-over-q.md),
  for $Y_{A'} = \mathbb{C} \otimes_{\mathbb{Q}} T_0(A')$
- [Bijectivity of the evaluation homomorphism](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/sep-closed-tensor-hom-bijective.md),
  for the isomorphism $\mathbb{C} \otimes_{\mathbb{Q}} K \to \mathbb{C}^I$, $c \otimes a \mapsto (c\, a^\sigma)_{\sigma \in I}$

## Proof sketch

Let $Y_{A'}$ be the tangent space of $A'_{\mathbb{C}}$ at the origin and $T_0(A')$ that of $A'$, a $\mathbb{Q}$-vector space. By
evaluation at the origin and the adjointness of pullback and differential, Shimura's (1.1), $D_{A'}$ is the dual of $Y_{A'}$,
and $\delta\beta$ is the transpose of $d\beta$ for $\beta \in \mathrm{End}(A')$. As $Y_{A'} = \mathbb{C} \otimes_{\mathbb{Q}} T_0(A')$, the $\mathbb{Q}$-linear forms on $T_0(A')$, extended
$\mathbb{C}$-linearly, form a $\mathbb{Q}$-subspace $D_{A', \mathbb{Q}}$ of $D_{A'}$, the $1$-forms defined over $\mathbb{Q}$, with
$D_{A'} = \mathbb{C} \otimes_{\mathbb{Q}} D_{A', \mathbb{Q}}$ and $\dim_{\mathbb{Q}} D_{A', \mathbb{Q}} = \dim_{\mathbb{Q}} T_0(A') = \dim A'$. An
endomorphism $\beta$ defined over $\mathbb{Q}$ is the extension of scalars of an endomorphism $\beta_0$ of $A'$, and
$d\beta$ is the $\mathbb{C}$-linear extension of the differential of $\beta_0$ at the origin, which preserves $T_0(A')$; so
$\delta\beta$ preserves $D_{A', \mathbb{Q}}$.

Every element of $\mathrm{End}(A') \otimes \mathbb{Q}$ has a positive integer multiple in $\mathrm{End}(A')$; so for $a \in K$ some
$n \ge 1$ has $\theta'(n a) = n\, \theta'(a) \in \theta'(K) \cap \mathrm{End}(A')$, which is defined over $\mathbb{Q}$, and
$\delta\theta'(a) = n^{-1} \delta\theta'(n a)$ preserves the $\mathbb{Q}$-structure $D_{A', \mathbb{Q}}$. As $K$ is commutative and
$\delta$ reverses products, $a \mapsto \delta\theta'(a)$ is a homomorphism of $\mathbb{Q}$-algebras, unital as
$\theta'(1) = \mathrm{id}_{A'}$, which makes $D_{A', \mathbb{Q}}$ a $K$-vector space, of some finite dimension $m$, so
$D_{A', \mathbb{Q}} \cong K^m$ and $\dim A' = m\,[K : \mathbb{Q}]$. Then
$D_{A'} \cong \mathbb{C} \otimes_{\mathbb{Q}} K^m \cong (\mathbb{C}^I)^m$, compatibly with the action of $K$, which on the
$\sigma$-th coordinate of each factor is multiplication by $a^\sigma$; the corresponding basis vectors are the $w_{\sigma j}$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 527, proof of Theorem 1 (the basis $\{w_{\sigma j} \mid \sigma \in I, 1 \leqq j \leqq m\}$ with
  $\delta\theta'(a)(w_{\sigma j}) = a^\sigma w_{\sigma j}$).
- K. A. Ribet, *Abelian varieties over $\mathbb{Q}$ and modular forms*, in Algebra and Topology 1992, Korea Advanced
  Institute of Science and Technology, Taejŏn, 1992, pp. 53–79; read in the author's version: §2, p. 2 (the field acts
  on the Lie algebra over $\mathbb{Q}$, so its degree divides the dimension).
