# Classical orbits of a C0 generator

If A generates T and x∈D(A), then T(t)x∈D(A), AT(t)x=T(t)Ax, and t↦T(t)x is C1 with derivative T(t)Ax for t≥0, using the right derivative at0. It is the unique classical solution of u'=Au with u(0)=x.

## Proof sketch

Commuting T(t) with the generator difference quotient gives domain invariance and its right derivative. At a positive time, the negative increment uses T(t-h)(T(h)-I)x/h and strong continuity, giving the same derivative. Continuity of T(t)Ax gives C1 regularity. For any other solution v, differentiate T(t-s)v(s) on0≤s≤t; the two terms cancel. Scalar functional separation makes this curve constant and proves uniqueness.

## Depends on

- [Strongly continuous operator semigroups](../../strongly-continuous-semigroup.md)
- [The infinitesimal generator of a C0 semigroup](../../semigroup-generator.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Proposition1.10 and its full difference-quotient/uniqueness proof, printed pp.6–7.
