# The formal category dual to additive operations

Let $A[r]=\operatorname{Hom}_{E_0}(\Gamma[r],E_0)\cong E^0B\Sigma_{p^r}/I_{p^r}$, dualizing with the source coefficient action. Let $s^*,t^*:E_0\to A[r]$ denote the source and target, respectively. The identity $A[0]\to E_0$ and the composition maps $A[r+s]\to A[r]_s\otimes_{E_0}{}_t A[s]$ make these complete local rings into a formal graded category scheme $\operatorname{Pow}$. For $r>0$ the further augmentation quotient is $E_0/p$; at $r=0$ set $\overline A[0]=E_0/p$. On the residue field $k$, source and target induce the identity and the $p^r$-power Frobenius. Right $\Gamma$-modules are equivalent to comodules for this data.

## Proof sketch

Finite-free duality turns the weightwise coalgebra and the composition product into the ring structure and the category maps. For a module $M$, the action is adjoint to $M\to\prod_r A[r]_s\otimes_{E_0}M$ with $E_0$-linearity through the target map; the Hom comonad laws become the coaction laws. The augmentation quotient of the total power operation is $x\mapsto x^{p^r}$ modulo $p$, giving the claimed residue target map.

For locality, put $X=B\Sigma_{p^r}$ and let $K$ be the residue theory of $E$. Finite-free base change identifies $E^0X\otimes_{E_0}k$ with the finite-dimensional $K^0X$. The multiplicative skeletal filtration on $K^0X$ is separated: the tower of cohomology of finite skeleta in each degree is Mittag–Leffler by finite dimensionality, so its Milnor $\lim^1$ vanishes. The augmentation ideal lies in positive filtration because $X$ has a single vertex. A separated descending filtration on this finite-dimensional vector space is eventually zero, so the augmentation ideal is nilpotent. Thus the special fibre and its nonzero transfer quotient are local. Finiteness over the complete Noetherian ring $E_0$ implies completeness and forces every maximal ideal to lie over its maximal ideal. For the composition tensor, the reduced source and target actions are related by an automorphism of the perfect field $k$, so its special fibre has residue $k$ and has nilpotent augmentation ideal as well.

## Depends on

- [The twisted bialgebra of additive power operations](../additive-operation-construction/additive-power-operation-twisted-bialgebra.md)
- [Finite freeness of additive operation weights](../additive-operation-construction/additive-operation-weight-finite-free.md)
- [Augmentation of p-power transfer ideals](../critical-weights-and-congruences/transfer-augmentation-ideal.md)

## Proof depends on

- [The Hom comonad of a twisted bialgebra](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/twisted-bialgebras/twisted-bialgebra-hom-comonad.md)
- [The canonical Frobenius operation class](../critical-weights-and-congruences/frobenius-operation-class.md)
- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)
- [Cohomological Atiyah–Hirzebruch spectral sequence](../../../../spectral-sequences/cohomological-atiyah-hirzebruch-spectral-sequence.md)
- [Milnor exact sequence](../../../../stable-homotopy-theory/milnor-exact-sequence.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §5.5 and Proposition 5.3 (pp. 352–353), §12.1 and Lemmas 12.1–12.2 (pp. 374–375); arXiv:0902.2499v2, §§5.7–5.8 and §§12.1–12.3.
