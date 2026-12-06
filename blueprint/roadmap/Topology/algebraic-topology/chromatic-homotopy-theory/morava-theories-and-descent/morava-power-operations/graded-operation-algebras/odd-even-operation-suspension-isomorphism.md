# The odd-to-even suspension isomorphism

For every i∈Z the suspension map $e_1:\Gamma^{1+2i}\to\Gamma^{2i}$ is an isomorphism of rings under E0, so its restriction functor on right modules is an equivalence.

## Proof sketch

Periodicity reduces to $e_1:\Gamma^{-1}\to\Gamma^{-2}$. In weight $p^k$, use the primitive and indecomposable modules of the suspended Thom description. The projection from odd primitives to odd indecomposables is an isomorphism by the exterior Hopf-algebra calculation. In the 2-periodic diagram of Remark 7.4, the suspended comparison from even indecomposables to the next even primitives is dual to multiplication by the reduced complex permutation Euler class, which identifies the transfer quotient with the restriction kernel. The composite through the odd term is therefore an isomorphism on both factors; in particular the map from odd primitives to the next even primitives is an isomorphism. The weight-one unit piece is the coefficient ring. Taking the sum over weights proves the result for the same ring homomorphism $e_1$.

## Depends on

- [Suspension homomorphisms of operation rings](operation-ring-suspension.md)
- [Noncanonical periodicity of operation rings](graded-operation-ring-periodicity.md)

## Proof depends on

- [Euler multiplication identifies transfer indecomposables with restriction primitives](symmetric-group-primitive-euler-isomorphism.md)
- [The odd free-power coefficient Hopf algebra is exterior](odd-generator-free-power-exterior-hopf-algebra.md)
- [The Thom-transfer kernel in degree minus q](graded-operation-transfer-kernel.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 7.13 and Remark 7.4, pp. 359, 361 (arXiv v2 Proposition 7.17 and Remark 7.5).
