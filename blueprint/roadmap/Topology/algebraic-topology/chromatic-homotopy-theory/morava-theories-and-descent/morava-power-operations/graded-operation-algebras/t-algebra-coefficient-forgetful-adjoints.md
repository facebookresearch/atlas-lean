# Both adjoints of the coefficient forgetful functor

The coefficient forgetful functor $U_E:\operatorname{Alg}_T^*\to\operatorname{Alg}_{E_*}$ reflects isomorphisms and admits left and right adjoints. It preserves all limits and colimits. These are ordinary algebraic categories using the omega-twisted graded coefficient convention.

## Proof sketch

T preserves filtered colimits and reflexive coequalizers, and its exponential comparison identifies finite coproducts of algebras with coefficient tensor products, so U_E preserves colimits; limits are created on underlying modules. Construct the left adjoint first on free coefficient algebras on the even and odd generators, with values T(E*) and T(omega^(1/2)), and extend by their colimit presentations. Beck gives the monadic comparison. The category of T-algebras is locally presentable from this sifted-colimit monad; a colimit-to-limit functor B↦Hom(U_EB, A) is represented, yielding the right adjoint G_E.

## Depends on

- [Algebras for algebraic power approximation](../algebraic-approximation/algebra-for-power-approximation-monad.md)
- [The monoidal coherence of algebraic approximation](../algebraic-approximation/approximation-monoidal-coherence.md)

## Proof depends on

- [The weight approximation preserves filtered colimits and reflexive coequalizers](../algebraic-approximation/weight-approximation-sifted-colimits.md)

## Expansion

ordinary algebra colimit presentations, Beck and locally-presentable representability exact inputs: source proof read; root generic/native admission must preserve the ordinary-category and both-parity free-generator model.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 4.12 and proof, pp.347–348 (arXiv v2 Proposition 4.23).
