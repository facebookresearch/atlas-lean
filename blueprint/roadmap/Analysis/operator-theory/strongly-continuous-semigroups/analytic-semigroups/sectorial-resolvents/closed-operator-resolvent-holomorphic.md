# Holomorphy of a closed-operator resolvent

The set ρ(A) is open. For λ∈ρ(A) and |h| ||R_λ||<1, R_(λ+h)=sum_(n≥0)(-h)^n R_λ^(n+1). The series converges in B(E,D(A)_graph), so λ↦R_λ is holomorphic there and in B(E), with nth derivative (-1)^n n!R_λ^(n+1).

## Proof sketch

On D(A), λ+h-A=(I+hR_λ)(λ-A). Neumann inversion gives the inverse and the displayed series. Also ||R_λx||_A≤((1+|λ|)||R_λ||+1)||x||, using AR_λ=λR_λ-I. Thus each series coefficient is bounded into the complete graph domain, with a geometric majorant. Power-series differentiation gives the derivative formula.

## Depends on

- [Resolvents of closed Banach-space operators](closed-banach-operator-resolvent.md)
- [The graph-norm domain of a linear operator](closed-operator-graph-norm.md)

## Proof depends on

- [Neumann-series inversion for bounded operators](bounded-operator-neumann-series.md)
- [A closed operator has a complete graph-norm domain](closed-operator-graph-domain-complete.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Remark1.16(c), equations(1.5),(1.6), printed p.10.
