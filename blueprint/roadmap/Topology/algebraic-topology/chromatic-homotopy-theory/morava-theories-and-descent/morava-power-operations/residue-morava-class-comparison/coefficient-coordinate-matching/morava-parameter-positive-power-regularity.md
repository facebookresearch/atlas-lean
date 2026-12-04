# Every positive power of the Morava parameter sequence remains regular

Let k be any perfect field of characteristic p, let n≥1, and use the actual coefficient chart \(R=W(k)[[u_1,\ldots,u_{n-1}]]\). For every positive integer list \(a_0,\ldots,a_{n-1}\), multiplication by \(p^{a_0}\) is injective on R, and multiplication by \(u_j^{a_j}\) is injective on \(R/(p^{a_0},u_1^{a_1},\ldots,u_{j-1}^{a_{j-1}})\) for 1≤j<n. These quotients are nonzero. For an even graded coefficient ring with degree-zero R and a chosen unit in degree −2, the same multiplication-injectivity assertions hold in every coefficient degree; the coefficient quotient modules in even degrees are nonzero, and odd degrees are zero.

## Proof sketch

The published Witt/p-regularity supplier makes multiplication by p injective on R; iteration gives injectivity for p^(a0). The principal coefficient-quotient theorem identifies R/(p^(a0)) with (W(k)/(p^(a0)))[[u_1,…,u_(n−1)]]. The truncated-parameter quotient and coefficient-shift theorem then prove injectivity of every next parameter power. The whole power ideal is contained in the maximal ideal (p,u_1,…,u_(n−1)), so each quotient is nonzero. Multiplication by the specified graded period unit identifies each even coefficient degree with R as an R-module, while odd degrees are zero; it transports the same injections and quotient descriptions. The proof uses powers of the actual chosen parameters, not a bare regularity inference from equality of a coefficient ring.

## Depends on

- [lubin tate deformation representability](../../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [morava coefficient p regularity](../../cyclic-cochain-proof/morava-coefficient-p-regularity.md)
- [graded ring over commutative base](../../../../../../../Algebra/modules/graded-module-constructions/graded-ring-over-commutative-base.md)

## Proof depends on

- [formal series principal coefficient quotient](formal-series-principal-coefficient-quotient.md)
- [truncated parameter quotient module model](truncated-parameter-quotient-module-model.md)
- [untruncated parameter powers are regular](untruncated-parameter-powers-are-regular.md)

## Sources

- C. Rezk, Notes on the Hopkins–Miller theorem, Contemporary Mathematics220(1998)313–366. — [checked source](https://doi.org/10.1090/conm/220/03107), §5.10, printedp323, actual universal deformation chart W(k)[[u]]; Proposition6.5 and §6.9, printedpp325–327.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), coeff_mul/coeff_X_pow and the complete coefficient-shift proof of X_pow_dvd_iff, lines218–220,414–416 and604–658. The multi-variable quotient model is the explicit finite coefficient decomposition here.
