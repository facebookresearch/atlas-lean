# Discrete powers and their Poissonization agree on controlled core vectors

On a real or complex Banach space, let V_n be linear contractions and a_n>0 tend to infinity. If B_n=a_n(V_n-I) and x_n→x with B_nx_n norm bounded, then sup_(0≤t≤T)||V_n^floor(a_nt)x_n-exp(tB_n)x_n||→0 for every finite T≥0.

## Proof sketch

Put m=floor(a_nt). Chernoff gives an error at most sqrt(m)||B_nx_n||/a_n. Changing the exponential time from m/a_n to t adds at most ||B_nx_n||/a_n by its contraction derivative bound. Thus the total is at most (sqrt(T/a_n)+1/a_n)||B_nx_n||, uniformly in t.

## Depends on

- [Poissonization of a discrete contraction](poissonized-contraction-generator.md)

## Proof depends on

- [The Chernoff power-versus-exponential estimate](chernoff-power-exponential-estimate.md)
- [Classical orbits of a C0 generator](../../analytic-semigroups/generator-characterizations/classical-generator-orbits.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.22 final comparison step, printed p.89; explicit varying-vector/rate deduction.
