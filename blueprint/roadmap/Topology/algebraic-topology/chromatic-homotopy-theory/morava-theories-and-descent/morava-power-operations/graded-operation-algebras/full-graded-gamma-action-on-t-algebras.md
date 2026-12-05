# The full graded Gamma action on T-algebras

Transporting $\widetilde U^*$ across $V^*$ gives a functor $U:\operatorname{Alg}_T^*\to\operatorname{Alg}_\Gamma^*$, where the target consists of commutative algebra objects in the omega-twisted parity Gamma-module category. This preserves the entire graded coefficient algebra and has the full odd as well as even additive action. It is plethyistic: it reflects isomorphisms and has both adjoints.

## Proof sketch

Transport the commutative algebra object along the symmetric monoidal equivalence. The coefficient forgetful functor $U'$ on parity right-$\Gamma$-modules is strong symmetric monoidal and has the degreewise right adjoint given by right-linear $\operatorname{Hom}_{E_0}(\Gamma,-)$ with the action by precomposition. The induced lax symmetric monoidal structure on the right adjoint lifts it to commutative algebra objects. Consequently $U'$ on algebras preserves colimits, and it also preserves limits, which are created on the underlying modules. This functor reflects isomorphisms. The composite $U'U$ preserves limits and colimits by the coefficient adjunctions for $T$-algebras, so conservativity of $U'$ makes both limit and colimit comparisons for $U$ isomorphisms. The two operation-algebra categories are algebras for finitary monads on the coefficient module category: for $\Gamma$ the free algebra first takes the free right action in each parity and then takes the twisted symmetric algebra. The ordinary two-adjoint criterion gives the adjoints of $U$. An isomorphism on graded coefficient algebras is already an isomorphism on the underlying $T$-algebras.

## Depends on

- [The full twisted graded Gamma-module equivalence](twisted-graded-gamma-module-equivalence.md)
- [An algebra for a twisted bialgebra](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/twisted-bialgebras/twisted-bialgebra-algebra.md)

## Proof depends on

- [The two-adjoint criterion for ordinary algebra categories](ordinary-algebra-two-adjoint-criterion.md)
- [The graded coefficient-tensor comparison](graded-coefficient-tensor-comparison.md)
- [Both adjoints of the coefficient forgetful functor](t-algebra-coefficient-forgetful-adjoints.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 7.18 and proof, p. 362 (arXiv v2 Proposition 7.25).
