# The exponential comparison for algebraic approximation

There are natural isomorphisms

$$\gamma_r:\mathbb T(N_1)\otimes_{E_*}\cdots\otimes_{E_*}\mathbb T(N_r)\xrightarrow{\sim}\mathbb T(N_1\oplus\cdots\oplus N_r),$$

with γ0:E*≅T(0). These use the twisted parity tensor product and all r≥0.

## Proof sketch

For finite-free spectral inputs, the binomial formula gives the comparison weightwise and finite-free Künneth gives its homotopy tensor formula. The Kan B-complex presentation extends it using shuffle and direct sum. At H0 the shuffle is an isomorphism. The remaining map is a colimit comparison from product finite-free comma categories to the comma category over ⊕N_i; the direct-sum functor has a left adjoint obtained by duplicating F and projecting its map to each N_i, so it is final. This proves the comparison. For r=0 only weight 0 survives.

## Depends on

- [Algebraic approximation to Morava E power operations](../morava-e-power-operation-monad.md)
- [Even-periodic modules as twisted parity modules](../../../../../../CategoryTheory/monoidal-categories/twisted-graded-tensor-categories/even-periodic-graded-module-equivalence.md)

## Proof depends on

- [The finite-sum binomial formula for extended powers](../localized-extended-powers/extended-power-binomial-formula.md)
- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [Finite-free module homotopy is an equivalence](../module-completion-and-freeness/finite-free-module-homotopy-equivalence.md)
- [The finite-free Kan-extension coequalizer](finite-free-kan-coequalizer.md)


- [The simplicial shuffle comparison in degree zero](degree-zero-shuffle-tensor-comparison.md)
- [Finality of the direct sum on finite-free comma categories](finite-free-sum-comma-finality.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.6 and Proposition 4.7, pp. 345–346 (arXiv v2 §§4.13–4.14).
