# Elements of a product-preserving presheaf admit finite coproducts

If C has finite coproducts and F∈P_Σ(C), then C/F admits finite coproducts and is sifted. An initial object is (0,*); the coproduct of (c,u) and (d,v) is (c⊔d,w), where w corresponds to (u,v) under F(c⊔d)≃F(c)×F(d).

## Proof sketch

A map from the proposed coproduct to (e,t) is a map c⊔d→e together with its coherent element comparison. The coproduct mapping-space formula and F(c⊔d)≃F(c)×F(d) identify this space with the product of the two individual element mapping spaces. The same calculation at 0 proves initiality. Apply the finite-coproduct siftedness criterion.

## Depends on

- [Sifted presheaf completion](sifted-presheaf-completion.md)
- [The category of elements presents a presheaf](presheaf-elements-density.md)

## Proof depends on

- [Finite coproducts make an infinity-category sifted](finite-coproducts-imply-sifted.md)

## Sources

- Jacob Lurie, [*Higher Topos Theory*, corrected author edition of 2 August 2012](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Annals of Mathematics Studies 170, Princeton University Press (2009), Definition 5.5.8.8 (the finite-product condition), Proposition 5.1.3.1 (Yoneda), and the right-fibration model of §2.2.1. The displayed coproduct is obtained by taking the matching mapping-space fibres; siftedness uses the cofinal diagonal criterion in Definition 5.5.8.1 and Theorem 4.1.3.1.
