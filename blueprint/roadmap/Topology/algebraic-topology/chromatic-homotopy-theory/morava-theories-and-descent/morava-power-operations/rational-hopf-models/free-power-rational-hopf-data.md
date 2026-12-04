# The actual rational free-power Hopf data

For q∈Z, H_q=T(omega^(q/2)) tensor Q is a Hopf object in C_R^omega with external pieces H_q[m]=T_m(omega^(q/2)) tensor Q. Its multiplication is T(fold) composed with gamma2, its coproduct is gamma2^(-1) composed with T(diagonal), its counit is T(−→0), and its antipode is T(−id). All these maps are constructed on T before rationalization and then base-extended with Q. Its external weight-zero piece is R and its positive-weight counit is zero.

## Proof sketch

The additive input omega^(q/2) has its fold, diagonal,zero andnegative maps. The strongly monoidal exponential functor T transports their group/bimonoid diagrams to the specified multiplication/comultiplication/unit/counit/antipode diagrams. The weight laws and binomial splitting give the external weightdecomposition. T0 is the coefficientunit and T_m(0)=0 for m>0 by the finite-free zero-input value,so connectedness holds. Rationalizing the coefficientmodules preserves these tensor/directsum diagrams; this is ordinarytensorwithQ,not K(n)-completion.

## Depends on

- [The rational twisted coefficient category](rational-twisted-coefficient-category.md)
- [The fixed braided Hopf-object model](braided-hopf-object-model.md)
- [Connected external weight data of a Hopf object](connected-external-hopf-weight-data.md)

## Proof depends on

- [The monoidal coherence of algebraic approximation](../algebraic-approximation/approximation-monoidal-coherence.md)
- [The weight laws of the power-approximation monad](../algebraic-approximation/power-approximation-weight-laws.md)
- [The weight-m algebraic approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [The finite-sum binomial formula for extended powers](../localized-extended-powers/extended-power-binomial-formula.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.6–§4.11,pp. 345–348,and§7.1–§7.2,pp. 357–358; displayedfree-powerHopfstructure anditsrationalcomparison.
