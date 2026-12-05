# Absolute bounds for the sectorial exponential integral

Let A be sectorial of type(K,φ), π/2<θ_0≤θ⟨φ, r,t⟩0. The Γ(r,θ) integral of exp(tλ)R_λ(A) converges absolutely in B(E). Its norm is at most K[2 integral_r^infinity exp(t s cosθ)/s ds +2θ exp(tr)].

## Proof sketch

On each ray use ||R_λ||≤K/|λ| and Re λ=s cosθ<0. The ray majorant is integrable because r>0 and it decays exponentially. On the arc the derivative has norm r, canceling the resolvent denominator r; its length parameter is2θ and its exponential is bounded by exp(tr). Continuity of the resolvent on the compact arc gives integrability there.

## Depends on

- [Sectorial bounds in the generator convention](../sectorial-resolvents/right-sectorial-generator-convention.md)
- [The oriented sectorial contour integral](sectorial-contour-integral.md)

## Proof depends on

- [Holomorphy of a closed-operator resolvent](../sectorial-resolvents/closed-operator-resolvent-holomorphic.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Lemma2.22, full majorant computation, printed pp.58–59.
