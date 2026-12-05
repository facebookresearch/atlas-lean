# The exponential contour integral is independent of its contour parameters

For sectorial A with φ>π/2 and fixed t>0, the integral of exp(tλ)R_λ(A) on Γ(r,θ) is independent of r>0 and π/2<θ<φ.

## Proof sketch

Truncate two contours at radius R and close their difference by the upper and lower arcs between their endpoints. This is a closed curve in the open star-shaped resolvent sector. Banach-valued Cauchy gives zero. Each added arc has integral norm bounded by K times its angular length times exp(tR cos(min(θ,θ'))), which tends to zero. Absolute convergence then gives equality of the two infinite integrals.

## Depends on

- [Absolute bounds for the sectorial exponential integral](sectorial-contour-absolute-bounds.md)

## Proof depends on

- [Banach-valued Cauchy theorem on a star-shaped domain](banach-cauchy-starshaped.md)
- [Holomorphy of a closed-operator resolvent](../sectorial-resolvents/closed-operator-resolvent-holomorphic.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Lemma2.22, contour-deformation part of the proof, printed p.59.
