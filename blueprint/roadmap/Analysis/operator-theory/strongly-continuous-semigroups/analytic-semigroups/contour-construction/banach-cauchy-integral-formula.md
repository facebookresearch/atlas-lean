# Banach-valued Cauchy integral formula

Under the star-shaped Cauchy hypotheses, for z∈U outside γ([a,b]), define κ(γ,z)=(2πi)^-1 integral_a^b γ'(s)/(γ(s)-z) ds. Then (2πi)^-1 integral_a^b [γ'(s)/(γ(s)-z)]·f(γ(s)) ds=κ(γ,z) f(z).

## Proof sketch

Normalize γ by the explicit affine finite/native path comparison. The Poincare/FTC Cauchy theorem applied to each outside-pole scalar reciprocal proves the normalized path homologous to zero in U. For every bounded complex linear functional L, apply the actual interval-integral commutation to the Banach-valued Cauchy integrand and use complex linearity to pull its scalar coefficient. The existing native scalar Cauchy formula now gives L of the desired equality, with the same winding coefficient κ by the model dictionary. Compactness of the trace and its nonzero denominator give interval integrability. The actual Hahn–Banach norming-functional result separates points, proving the F-valued equality.

## Depends on

- [Banach-valued Cauchy theorem on a star-shaped domain](banach-cauchy-starshaped.md)
- [Complex curves on a finite interval with finitely many C1 pieces](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-piece-complex-curve.md)
- [The finite-piece integral of a real1-form](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-piece-real-one-form-integral.md)
- [The native finite subdivision predicate for a path](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/native-piecewise-c-one-path.md)

## Proof depends on

- [Affine comparison of finite-interval and native path integrals](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-interval-native-path-integral-comparison.md)
- [A star-shaped finite curve has native homology zero](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/star-shaped-curve-homology-zero-comparison.md)
- [A continuous linear map commutes with an interval Bochner integral](../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/continuous-linear-map-interval-integral.md)
- [Claim 3 in the proof of Cauchy's integral formula: `h ≡ 0`, so the formula holds](../../../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md)
- [A continuous dual functional norms a nonzero vector](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/norming-continuous-dual-functional.md)
- [The native curve integral equals its ordinary derivative integral](../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-curve-integral-ordinary-derivative.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Equation(2.15) and its dual-functional proof, printed p.58.
