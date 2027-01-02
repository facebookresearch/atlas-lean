# Weil carries a tangent structure

Let $k$ be a field and let **Weil** be the category of Weil algebras over $k$: the augmented
commutative $k$-algebras that are finite-dimensional over $k$ and whose augmentation ideal consists
of nilpotent elements, with the augmentation-preserving $k$-algebra homomorphisms. Its finite
products and its coproducts, given by the tensor product, are described on
[finite products and coproducts of Weil algebras](weil-finite-products-and-coproducts.md). Let
$W=k[x]/(x^2)$, and regard the tensor product as a monoidal structure on Weil with unit $k$. Then
the endofunctor
$T=W\otimes-:\mathbf{Weil}\to\mathbf{Weil}$ is the tangent functor of a
[tangent structure](../tangent-structures/tangent-structure.md)
on Weil whose structure maps are the following maps of Weil algebras tensored with identities:

- $p=\varepsilon_W\otimes-:T\Rightarrow1$, where $\varepsilon_W:W\to k$ is the augmentation;
- $0=\eta_W\otimes-:1\Rightarrow T$, where $\eta_W:k\to W$ is the unit;
- $+=(+)\otimes-:T_2\Rightarrow T$, where $T_2=W^2\otimes-$ and $+:W^2\to W$ sends both
  generators $x_1,x_2$ to $x$;
- $\ell=(\ell)\otimes-:T\Rightarrow T^2$, where $T^2=2W\otimes-$ and $\ell:W\to2W$ sends $x$ to
  $x_1x_2$;
- $c=(c)\otimes-:T^2\Rightarrow T^2$, where $c:2W\to2W$ exchanges $x_1$ and $x_2$.

Here $W^n$ and $nW$ are the $n$-th power and copower of $W$, so $T^n=nW\otimes-$ and
$T_n=W^n\otimes-$; these pullback powers are [foundational pullbacks](weil-finite-products-and-coproducts.md),
which every $T^m$ preserves. The universality of the vertical lift is the equalizer

$$
W^2\xrightarrow{\;v\;}2W\rightrightarrows W
$$

in Weil, where $v(x_1)=y_1y_2$ and $v(x_2)=y_2$ for $W^2=k[x_1,x_2]/(x_1^2,x_2^2,x_1x_2)$ and
$2W=k[y_1,y_2]/(y_1^2,y_2^2)$, and the parallel maps are $W\otimes\varepsilon_W$, sending $y_1$ to
$z$ and $y_2$ to $0$ in $W=k[z]/(z^2)$, and $\eta_W\circ(\varepsilon_W\otimes\varepsilon_W)$,
sending both $y_1$ and $y_2$ to $0$.

In a synthetic differential geometry model whose line $R$ is a commutative $k$-algebra object, the
[spectrum](../../../../Geometry/differential-geometry/synthetic-differential-geometry/kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md) $D=\operatorname{Spec}_R(k[x]/(x^2))$
is the first-order infinitesimal object, and the tangent functor is $(-)^D$.

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)
- [Finite products and coproducts of Weil algebras](weil-finite-products-and-coproducts.md)
- [Tangent structures and tangent categories](../tangent-structures/tangent-structure.md)

## Proof depends on

## Sources

- P. Leung, *Classifying tangent structures using Weil algebras*, Theory and Applications of
  Categories 32 (2017), no. 9, 286–337: Definitions 3.1 and 3.3 (Weil algebras and the category
  Weil); §4, Proposition 4.1, its table of structure maps and the equalizer recorded after it,
  and the opening paragraph of §4 for the synthetic tangent functor.
  [TAC](http://www.tac.mta.ca/tac/volumes/32/9/32-09abs.html).
