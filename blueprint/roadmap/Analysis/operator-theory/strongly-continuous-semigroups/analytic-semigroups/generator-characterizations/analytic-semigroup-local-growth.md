# Exponential bounds on a smaller analytic sector

For every analytic C0 semigroup and every0<θ<ψ, there are M≥1 and ω≥0 with ||T(z)||≤M exp(ω Re z) for z∈Σ_θ.

## Proof sketch

On the compact parametrized closed subsector |z|≤1, each orbit T(z)x is bounded: norm holomorphy gives continuity away from0 and strong convergence on a slightly larger smaller sector gives continuity at0. Uniform boundedness therefore supplies one operator bound M. Choose n=max(1,ceil(|z|)), so |z|≤n≤|z|+1 and |z/n|≤1. Write T(z)=T(z/n)^n. Then ||T(z)||≤M^n≤M exp(log(M)|z|), and Re z≥cosθ |z| converts this to the stated exponential bound.

## Depends on

- [Analytic C0 semigroups](analytic-c0-semigroup.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Definition2.24 and Remark2.26(a), printed pp.63,65; explicit local-bound/semigroup-growth deduction.
