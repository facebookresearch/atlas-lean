# Strickland's classifying map for the permutation subgroup

Let $E$ be the Morava $E$-theory of a height-$n$ formal group over a perfect field of characteristic $p$. Put $m=p^r$, $A[r]=E^0B\Sigma_m/I_m$, and let $L[r]$ be the ring representing the rank-$p^r$ subgroups of the universal deformation. Over the transfer quotient, the divisor of the complex permutation bundle $V_m$ is a subgroup: its coordinate algebra is $E^0\mathbb P(V_m)$ modulo the transfers pulled back to the projective bundle, and its embedding in the formal group is induced by the tautological-line map to $\mathbb{CP}^{\infty}$. The $E_0$-algebra map $L[r]\to A[r]$ classifying this particular subgroup is an isomorphism (the coefficient action on $A[r]$ is the ordinary source action).

## Proof sketch

Strickland describes the divisor on transitive abelian $p$-subgroups, where the permutation representation is the regular representation and the divisor is the sum of the points of the corresponding level structure. In Rezk's setting, the relative Thom pushout identifies the same divisor, with its map from the function ring, as the kernel of the universal operation isogeny. Strickland's comparison uses the two finite free rings of equal rank. On the special fibre the subgroup ring is Artinian Gorenstein; Strickland checks that its socle generator maps to a nonzero power of the reduced permutation Euler class, so the classifying map is injective there. The rank equality and Nakayama then give the isomorphism. The rank-$1$ trivial subgroup gives the identity comparison at $r=0$.

## Depends on

- [Finite subgroups of the universal formal group](strickland-finite-subgroup-representability.md)
- [The symmetric-group cohomology transfer quotient](../additive-operation-construction/symmetric-group-transfer-quotient.md)

## Proof depends on

- [The Morava E-theory Hopf ring of symmetric groups](../additive-operation-construction/strickland-symmetric-group-hopf-ring.md)
- [Finite freeness of the p-power transfer quotient](../additive-operation-construction/morava-e-weight-p-transfer-quotient-finite-free.md)
- [The relative-power Thom kernel pushout](relative-power-thom-kernel-pushout.md)
- [Euler multiplication identifies transfer indecomposables with restriction primitives](../graded-operation-algebras/symmetric-group-primitive-euler-isomorphism.md)

## Sources

- N. P. Strickland, [*Morava E-theory of symmetric groups*](https://doi.org/10.1016/S0040-9383(97)00054-2), Topology 37(4) (1998), 757–779; [arXiv:math/9801125v1](https://arxiv.org/abs/math/9801125), §9, Proposition 9.1 and Theorem 9.2, printed pp. 14–16.
- N. P. Strickland, [correction to *Morava E-theory of symmetric groups*](https://doi.org/10.1016/S0040-9383(98)00043-3), Topology 38(4) (1999), 931 (MR 1679805).
- N. P. Strickland, [*Finite subgroups of formal groups*](https://doi.org/10.1016/S0022-4049(96)00113-2), Journal of Pure and Applied Algebra 121(2) (1997), 161–208; [author's expanded edition](https://strickland1.org/research/subgp.pdf), Theorem 10.1 and Proposition 10.15 for the rank and special-fibre socle calculation.
- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Lemma 12.5 and Theorem 12.6 (pp. 376–378); arXiv:0902.2499v2, Lemma 12.7 and Theorem 12.9, identifying the comparison with the universal operation kernel.
