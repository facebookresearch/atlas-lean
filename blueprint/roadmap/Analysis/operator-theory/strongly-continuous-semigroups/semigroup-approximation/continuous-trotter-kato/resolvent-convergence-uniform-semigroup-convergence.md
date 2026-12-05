# Strong resolvent convergence gives uniform semigroup convergence

Under joint type(M,ω) bounds, strong convergence R_λ(A_n)→R_λ(A) at one real λ>ω implies sup_(0≤t≤T)||T_n(t)x-T(t)x||→0 for every x and finite T.

## Proof sketch

Approximate x by Rz, using the dense generator domain. Split (T_n-T)Rz into T_n(R-R_n)z, R_n(T_n-T)z, and (R_n-R)T(t)z. The first and third vanish uniformly by stability and compactness of the target orbit. For the middle term approximate z by Rw; the approximation error is uniformly small, and the double-resolvent bridge bounds the remaining term by M exp(ω_+T)T sup_(s≤T)||(R_n-R)T(s)w||, which tends to0 uniformly on the compact orbit.

## Depends on

- [Joint exponential stability bounds for an approximation family](joint-semigroup-stability.md)

## Proof depends on

- [Uniform convergence on compact sets from bounded strong convergence](strong-convergence-uniform-on-compact-sets.md)
- [The double-resolvent bridge between approximating semigroups](double-resolvent-semigroup-bridge.md)
- [Generators have closed graphs and dense domains](../../semigroup-generator-closed-dense.md)
- [The Laplace resolvent of a C0 semigroup](../../laplace-resolvent.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14(c)⇒(d), full direct double-resolvent proof, printed pp.84–85.
