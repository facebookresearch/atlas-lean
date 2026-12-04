# Higher regularity from the first smoothing estimate

Suppose a bounded C0 semigroup with generator A satisfies T(t)E⊂D(A) and ||AT(t)||≤C/t for t>0. Then T(t)E⊂D(A^n), ||A^nT(t)||≤(Cn)^n t^-n for n≥1, and T is C-infinity in operator norm on positive times with nth derivative A^nT(t).

## Proof sketch

Factor T(t)=T(t/n)^n and use generator commutation on the domain. Each factor maps into D(A), giving A^nT(t)=(AT(t/n))^n and the bound. Classical orbits give norm continuity away from0 through their uniform derivative bound. A second-order orbit remainder on D(A²) is O(h²)||A²T(t)||, uniformly on the unit ball, so the operator-norm derivative is AT(t). Factoring A^nT(t)=A^nT(s)T(t-s) at a fixed0<s<t then differentiates each higher power; continuity follows from the same factorization.

## Depends on

- [Strongly continuous operator semigroups](../../strongly-continuous-semigroup.md)
- [The infinitesimal generator of a C0 semigroup](../../semigroup-generator.md)
- [Powers and domains of a partial linear operator](../sectorial-resolvents/powers-of-a-partial-linear-operator.md)

## Proof depends on

- [Classical orbits of a C0 generator](classical-generator-orbits.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.25, proof steps5–6 and addendum, printed pp.64–65.
