# The infinitesimal object Spec_R(W) of a Weil algebra

Let $k$ be a commutative ring in $\mathbf{Set}$, let $\mathcal E$ have finite limits, and let
$R$ be a commutative $k$-algebra object of $\mathcal E$. Here the external $k$-algebra structure
is a unital ring map $k\to\operatorname{Hom}_{\mathcal E}(1,R)$, specifying the scalar constants
used by polynomial morphisms. Precomposition with $T\to1$ gives the $k$-algebra structure on
$\operatorname{Hom}_{\mathcal E}(T,R)$. No constant-object functor, field or characteristic
hypothesis on $k$ is assumed.

A **Weil algebra over $k$**, in the sense used here, is $W=k^N$ with $N\geq1$, a commutative
$k$-bilinear multiplication, unit $e_0=(1,0,\ldots,0)$, and augmentation
$\pi:W\to k$ given by the first coordinate. The kernel $I$ is an ideal and satisfies $I^N=0$.
These fixed coordinates are part of the description. Write
$e_i e_j=\sum_\ell\gamma_{\ell ij}e_\ell$ for its structure constants.

Choose a finite unital $k$-algebra presentation
$W\cong k[X_1,\ldots,X_h]/(p_1,\ldots,p_m)$. Its **spectrum relative to $R$** is

$$
\operatorname{Spec}_R(W)
=\{x\in R^h\mid p_1(x)=\cdots=p_m(x)=0\}.
$$

This is a finite-limit construction. It represents, for every parameter object $T$, unital
$k$-algebra homomorphisms $W\to\operatorname{Hom}_{\mathcal E}(T,R)$, with the $k$-algebra
structure induced by $R$. Different presentations give canonically isomorphic representing
objects. Unitality is essential; it is not merely preservation of multiplication.

The augmentation induces a canonical base point $b:1\to\operatorname{Spec}_R(W)$,
using the canonical identification $\operatorname{Spec}_R(k)\cong1$.
There is also a canonical identification $\operatorname{Spec}_R(k[\epsilon])\cong D$,
carrying the augmentation base point to $0_D$.

The scalar extension $R\otimes W$ has underlying object $R^N$, multiplication given by the same
finite structure-constant formula over $R$, unit $(1,0,\ldots,0)$, and augmentation
$\pi_R:R^N\to R$, the first projection. Its augmentation ideal is $R^{N-1}$ and its $N$-fold
product is zero. Here $R\otimes W$ denotes this construction from finite products, not an
assumption that an ambient tensor product or colimit exists.

## Depends on

- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/cartesian-monoidal-categories-and-algebra-objects/commutative-ring-object.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [First-order infinitesimals](../the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, (12.1) and the definition of $\operatorname{Spec}$
  before Axiom $2_k$; §I.16, the definition of a Weil algebra and (16.1)–(16.3), including
  augmentation and the nilpotence identity (16.2).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
