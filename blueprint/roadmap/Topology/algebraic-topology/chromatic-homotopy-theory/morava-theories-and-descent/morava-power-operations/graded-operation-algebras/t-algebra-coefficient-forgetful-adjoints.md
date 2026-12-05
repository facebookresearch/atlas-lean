# Both adjoints of the coefficient forgetful functor

The coefficient forgetful functor $U_E:\operatorname{Alg}_T^*\to\operatorname{Alg}_{E_*}$ reflects isomorphisms and admits left and right adjoints. It preserves all limits and colimits. These are ordinary algebraic categories using the omega-twisted graded coefficient convention.

## Proof sketch

Limits are created on graded coefficient modules by both algebra forgetful functors. On the colimit side the exponential comparison identifies finite coproducts with coefficient tensor products. Filtered colimits and reflexive coequalizers are computed on coefficient modules, since $T$ and the free coefficient-algebra monad preserve them. Arbitrary coproducts are filtered colimits of finite ones, and an arbitrary coequalizer can be made reflexive by adjoining the target to the source of the pair. This proves preservation of small colimits. Apply the ordinary two-adjoint criterion to the two finitary monads on the locally presentable category of graded coefficient modules. Both forgetful functors detect isomorphisms on those modules. Beck's theorem over coefficient algebras applies because $U_E$ reflects isomorphisms, has both adjoints, and preserves the requisite coequalizers and equalizers; this supplies the monadic and comonadic comparisons.

## Depends on

- [Algebras for algebraic power approximation](../algebraic-approximation/algebra-for-power-approximation-monad.md)
- [The monoidal coherence of algebraic approximation](../algebraic-approximation/approximation-monoidal-coherence.md)

## Proof depends on

- [The two-adjoint criterion for ordinary algebra categories](ordinary-algebra-two-adjoint-criterion.md)
- [The exponential comparison for algebraic approximation](../algebraic-approximation/approximation-exponential-comparison.md)
- [The weight approximation preserves filtered colimits and reflexive coequalizers](../algebraic-approximation/weight-approximation-sifted-colimits.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.10 and Proposition 4.12, pp. 347–348 (arXiv v2, §§4.22–4.23), for the adjoints and both algebra comparisons.
