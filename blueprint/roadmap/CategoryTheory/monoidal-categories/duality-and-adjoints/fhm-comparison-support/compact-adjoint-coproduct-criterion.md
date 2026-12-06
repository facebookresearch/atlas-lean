# Compact generators and coproducts under an adjunction

Let $A$ be an additive category compactly detected by $\mathcal G$, and let
$B$ be any additive category. Let $P:A\to B$ be an additive functor with
right adjoint $Q$. If $Q$ preserves coproducts, $P$ takes compact objects to
compact objects. Conversely, if $PK$ is compact for every $K\in\mathcal G$,
then $Q$ preserves coproducts. Here the comparisons for $B$ range over its
existing small coproducts.

## Proof sketch

Test the comparison $\coprod_i QY_i\to Q(\coprod_i Y_i)$ on $A(K,-)$.
For compact $K$ it identifies, by adjunction, with the compactness comparison
$\bigoplus_i B(PK,Y_i)\to B(PK,\coprod_i Y_i)$. If $Q$ preserves coproducts
this comparison is an isomorphism for each compact $K$. Conversely, if it is
an isomorphism for every detector $K$, detection makes the original map an
isomorphism.

## Depends on

- [Compact detection in an additive category](compactly-detected-additive-category.md)
- [adjunction](../../../adjunctions-and-kan-extensions/adjunction.md)

## Sources

- H. Fausk, P. Hu and J. P. May, *Isomorphisms between left and right adjoints*,
  Theory and Applications of Categories 11 (2003), 107–131, [published edition](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf),
  Lemma 7.4 and its proof, p. 125.
