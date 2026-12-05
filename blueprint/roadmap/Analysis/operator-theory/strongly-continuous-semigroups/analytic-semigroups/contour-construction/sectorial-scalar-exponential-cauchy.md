# Scalar exponential Cauchy formula on a sectorial contour

For r>0, π/2<θ<π, complex w≠0 with |arg w|<θ-π/2, and a outside Γ(r,θ), the normalized Γ integral of exp(wλ)/(λ-a) equals exp(wa) if $|a|<r$ or $|\arg a|>\theta$, and equals0 if |a|>r and |arg a|<θ.

## Proof sketch

Close Γ at large radius R by the left arc from θ to2π-θ. The added integral tends to zero because Re(wR exp(iα)) is uniformly negative on that arc. Cauchy's formula reduces the finite closed integral to its scalar index about a. The index is1 in the left region: move a to0 without crossing the contour and evaluate the two radial logarithms and two angular arcs, whose sum is2πi. It is0 in the right region: move a outward along its ray and use the integral bound at large |a|. The index is constant along these paths since its derivative in a is the integral of the derivative of -(λ-a)^-1 along a closed curve, hence zero.

## Depends on

- [The oriented sectorial contour integral](sectorial-contour-integral.md)

## Proof depends on

- [Claim 3 in the proof of Cauchy's integral formula: `h ≡ 0`, so the formula holds](../../../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.23(a),(c), the two scalar Cauchy evaluations, printed pp.60–62.
