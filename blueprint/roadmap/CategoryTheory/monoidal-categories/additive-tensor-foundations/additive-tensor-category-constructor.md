# Constructing the ordinary additive tensor datum

Let $\mathcal C$ be an ordinary preadditive category with finite biproducts, a monoidal structure, a symmetry satisfying the two hexagons and the involution equation, and tensor whiskering that preserves sums and zero morphisms. These data make $\mathcal C$ an additive tensor category: tensoring in either variable preserves finite biproducts.

## Construction

For a finite biproduct $(B,\iota_j,\pi_j)$, its totality identity is $\sum_j\iota_j\circ\pi_j=1_B$. Additivity and functoriality of $X\otimes-$ transport the Kronecker equations and that identity, so the totality criterion makes $X\otimes B$ a biproduct of the $X\otimes X_j$. The same argument applies to $-\otimes X$. For the empty family it sends the zero identity to the zero identity, preserving the zero object. The monoidal and symmetric coherence is exactly the assumed coherence data.

## Depends on

- [Preadditive category](preadditive-category.md)
- [Finite biproducts](finite-biproducts.md)
- [Coherent monoidal structure](monoidal-category.md)
- [Symmetric monoidal structure](symmetric-monoidal-category.md)
- [Tensor additivity](monoidal-preadditive-category.md)

## Proof depends on

- [Finite biproduct totality criterion](finite-biproduct-totality-criterion.md)
- [Additive functors preserve finite biproducts](additive-functor-preserves-finite-biproducts.md)
- [Left tensor comparison](left-tensor-distributes-biproducts.md)
- [Right tensor comparison](right-tensor-distributes-biproducts.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [published edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §2.1, p. 331. The displayed construction derives tensor preservation from the settled ordinary categorical inputs listed above.
