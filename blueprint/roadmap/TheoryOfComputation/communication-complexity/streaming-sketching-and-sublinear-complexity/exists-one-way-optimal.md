# Optimal one-way protocols exist

For finite nonempty input types, a nonempty
promise domain `D`, and `0 ≤ ε < 1/2`, some one-way deterministic protocol computing `f`
on `D` has one-way cost exactly `D^→(f, D)`, and some one-way randomized protocol
`ε`-accurate on `D` has one-way cost exactly `R_ε^→(f, D)`. In particular both feasible
sets are nonempty, so neither `sInf` above uses the `sInf ∅ = 0` fallback. The
total-function case is `D = Set.univ`.

## Sources

- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, doi:10.1007/s000370050018; E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2, doi:10.1017/CBO9780511574948.
