# Compact detection in an additive category

An object $K$ of an additive category $A$ is compact if $A(K,-)$ takes
small coproducts to direct sums. The category is compactly detected by a set
$\mathcal G$ if $A$ has all small coproducts, every $K\in\mathcal G$ is compact,
and a morphism $a$ is invertible exactly when every $A(K,a)$ with
$K\in\mathcal G$ is invertible. In the symmetric monoidal case the unit is
required to be compact and to belong to $\mathcal G$.

## Construction

The compactness test uses the canonical homomorphism
$\bigoplus_i A(K,X_i)\to A(K,\coprod_i X_i)$ induced by the coproduct injections.
Detection tests each morphism by the homomorphisms given by postcomposition.

## Depends on

- [category](../../../categories-and-functors/category.md)

## Sources

- H. Fausk, P. Hu and J. P. May, *Isomorphisms between left and right adjoints*,
  Theory and Applications of Categories 11 (2003), 107–131, [published edition](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf),
  Definition 7.3, p. 125.
