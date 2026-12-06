# The categorical universal property of KK

Let F be a functor from separable complex C*-algebras and *-homomorphisms to an additive
category D. Assume F identifies homotopic maps, sends each rank-one compact corner to an
isomorphism, and sends every *-split extension to the biproduct decomposition determined
by its ideal inclusion and chosen *-section. There is a unique functor F̄:KK→D with
F=F̄∘kk.

## Proof sketch

For x∈KK₀(A,B), apply Higson’s natural-transformation property to the abelian-group
functor Hom_D(F(A),F(−)), sending 1_A to id_{F(A)}. The product description proves
functoriality and uniqueness. The ordinary KK category has already been constructed.

## Depends on

- [The ordinary Kasparov category](kk-category.md)
- [Additivity of the Kasparov category](kk-additive-category.md)

## Proof depends on

- [Higson’s natural-transformation property](kk-natural-transformation-property.md)
- [Associativity of the Kasparov product](../kasparov-products/kasparov-product-associativity.md)

## Sources

- Nigel Higson, A characterization of KK-theory, Pacific Journal of Mathematics 126(2) (1987), 253–276 — [checked edition](https://msp.org/pjm/1987/126-2/pjm-v126-n2-p04-s.pdf), Theorem 4.5 and immediately preceding hypotheses, p.269.
