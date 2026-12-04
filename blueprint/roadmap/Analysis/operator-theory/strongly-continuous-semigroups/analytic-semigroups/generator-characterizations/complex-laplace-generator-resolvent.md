# Complex Laplace resolvents of a C0 semigroup

If a C0 semigroup on a complex Banach space satisfies ||T(t)||≤M exp(ωt), then every z with Re z>ω belongs to its generator's resolvent and R_zx=integral_0^infinity exp(-zt)T(t)x dt, with ||R_z||≤M/(Re z-ω).

## Proof sketch

The exponential majorant gives Bochner convergence. The generator difference quotient shows that each truncated weighted integral F_t lies in D(A) and AF_t=exp(-zt)T(t)x-x+zF_t. Let t tend to infinity and use closedness to obtain (z-A)R_zx=x. For x∈D(A), integrate the derivative of exp(-zt)T(t)x to get R_z(z-A)x=x. The same majorant gives the norm bound.

## Depends on

- [Strongly continuous operator semigroups](../../strongly-continuous-semigroup.md)
- [Resolvents of closed Banach-space operators](../sectorial-resolvents/closed-banach-operator-resolvent.md)

## Proof depends on

- [Generators have closed graphs and dense domains](../../semigroup-generator-closed-dense.md)
- [Classical orbits of a C0 generator](classical-generator-orbits.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Lemma1.18 and Proposition1.20, full weighted generator-integral/Laplace proof.
