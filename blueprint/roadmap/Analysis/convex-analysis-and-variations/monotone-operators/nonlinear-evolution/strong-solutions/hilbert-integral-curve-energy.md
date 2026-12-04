# Energy identity for a Hilbert integral curve

For a real Hilbert space H and finite real s≤t, if d is Bochner integrable on [s,t] and w(r)=w(s)-integral_s^r d(q)dq for s≤r≤t, then ||w(t)||²-||w(s)||²=-2 integral_s^t ⟨d(r),w(r)⟩dr.

## Proof sketch

Expand the squared norm using D=integral_s^t d. Substitute w(r)=w(s)-integral_s^r d in the right-hand side. Fubini applies because the double-pairing majorant is ||d(r)|| ||d(q)||, whose square-domain integral is finite. Symmetry of the real inner product makes twice the lower-triangle integral equal ||D||². The two expansions therefore agree.

## Depends on

- [Real and complex Hilbert spaces](../../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, existing public mathematical source — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean), integral_inner, lines89–97, and scalar-product integral commutation; direct Fubini energy calculation.
