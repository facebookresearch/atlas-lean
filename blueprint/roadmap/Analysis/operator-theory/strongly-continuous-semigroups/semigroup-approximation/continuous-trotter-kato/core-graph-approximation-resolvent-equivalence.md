# Core graph approximation is equivalent to strong resolvent convergence

Under joint type(M,ω) bounds, for a core D of A and real λ>ω, the condition that every f∈D has f_n∈D(A_n) with f_n→f and A_nf_n→Af is equivalent to R_λ(A_n)x→R_λ(A)x for every x∈E.

## Proof sketch

For a core vector f set x=(λ-A)f and x_n=(λ-A_n)f_n. Then ||R_nx-Rx||≤||R_n||||x-x_n||+||f_n-f||→0. The core-image lemma and the common resolvent norm bound extend this to all x. Conversely set f_n=R_n(λ-A)f; resolvent convergence gives f_n→f and A_nf_n=λf_n-(λ-A)f→Af.

## Depends on

- [Joint exponential stability bounds for an approximation family](joint-semigroup-stability.md)
- [Cores for closed Banach-space operators](../../operator-core.md)

## Proof depends on

- [The resolvent equation maps an operator core densely onto the space](core-resolvent-image-dense.md)
- [The Laplace resolvent of a C0 semigroup](../../laplace-resolvent.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14(b)⇔(c), full proof, printed pp.83–84.
