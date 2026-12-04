# The mod-p ring of the universal deformation chart

Let k be a perfect field of characteristic p, let Γ have finite height n≥1, and choose the actual universal coefficient chart \(R\cong W(k)[[u_1,\ldots,u_{n-1}]]\). Then \(R/(p)\cong k[[u_1,\ldots,u_{n-1}]]\), with the chosen parameters mapping to the same formal variables and Witt constants mapping by zeroth coefficient. This is the coefficient model of the chosen chart; it is not inferred from \(R/\mathfrak m=k\) alone.

## Proof sketch

The full perfect-ring Witt quotient equivalence identifies W(k)/(p) with k by zeroth coefficient. Compose the Witt quotient map with that equivalence to obtain a surjection with kernel (p). Apply the principal coefficient-quotient theorem to the chosen finite parameter type. The resulting formal-series quotient equivalence preserves each variable. Transport it across the actual universal-chart ring isomorphism. A unital ring isomorphism preserves the integer p, so the quotient is exactly R/(p). The proof is coefficientwise and uses neither a guessed residue-field lift nor a spectrum equivalence.

## Depends on

- [lubin tate deformation representability](../../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)
- [perfect witt mod p residue equivalence](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors/perfect-witt-mod-p-residue-equivalence.md)

## Proof depends on

- [formal series principal coefficient quotient](formal-series-principal-coefficient-quotient.md)

## Sources

- C. Rezk, Notes on the Hopkins–Miller theorem, Contemporary Mathematics220(1998)313–366. — [checked source](https://doi.org/10.1090/conm/220/03107), §4.5–4.6 and §5.10, printed pp318–319 and323, the actual W(k)-power-series coefficient chart; §6.9, printed pp326–327, its mod-p power-series model.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Complete.lean), ker_constantCoeff, lines98–100; quotientPEquiv and quotientPEquiv_mk, lines105–111, full perfect-ring/CharP/prime context.
