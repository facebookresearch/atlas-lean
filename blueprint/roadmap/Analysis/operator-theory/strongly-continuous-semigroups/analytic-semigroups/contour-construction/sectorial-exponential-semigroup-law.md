# Semigroup law for the sectorial exponential operators

For all s,t≥0, S_A(t)S_A(s)=S_A(s)S_A(t)=S_A(t+s).

## Proof sketch

For positive s,t choose nested contours r<r' and π/2<θ'<θ<φ. Apply the resolvent identity inside the absolutely convergent double integral. For λ on the inner-left contour, the outer contour integral exp(sμ)/(μ-λ) equals2πi exp(sλ); for μ on the outer-right contour, the inner integral exp(tλ)/(λ-μ) is0. Scalar Cauchy therefore leaves the single contour integral with exp((s+t)λ). Cases with a zero time follow from S_A(0)=I.

## Depends on

- [Exponential operators defined by a sectorial contour](sectorial-exponential-operators.md)

## Proof depends on

- [The exponential contour integral is independent of its contour parameters](sectorial-contour-independence.md)
- [Scalar exponential Cauchy formula on a sectorial contour](sectorial-scalar-exponential-cauchy.md)
- [The first resolvent identity for a closed operator](../sectorial-resolvents/first-closed-operator-resolvent-identity.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.23(a), full nested-contour/Fubini proof, printed pp.60–61.
