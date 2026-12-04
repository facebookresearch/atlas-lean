# Discrete Trotter–Kato core criterion for contractions

Let T be a C0 contraction semigroup on a real or complex Banach space, with generator A and core D. For linear contractions V_n and positive rates a_n→infinity, uniform compact-time strong convergence V_n^floor(a_nt)x→T(t)x for every x is equivalent to: for every f∈D there are f_n→f with a_n(V_n-I)f_n→Af.

## Proof sketch

Set B_n=a_n(V_n-I); their Poissonized semigroups are contractions. Core approximation gives convergence of those exponentials by the continuous stable criterion. The controlled core-vector comparison then gives convergence of discrete powers on D and, by contraction/density, on all E. Conversely discrete convergence gives convergence of the Poissonization; the continuous criterion gives the required graph approximants for the bounded B_n.

## Depends on

- [Cores for closed Banach-space operators](../../operator-core.md)
- [Poissonization of a discrete contraction](poissonized-contraction-generator.md)

## Proof depends on

- [Trotter–Kato equivalences under a common stability bound](../continuous-trotter-kato/stable-trotter-kato-equivalences.md)
- [Discrete powers and their Poissonization agree on controlled core vectors](core-vector-discrete-exponential-comparison.md)
- [Discrete convergence implies convergence of its Poissonization](discrete-convergence-poissonized-convergence.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14 and Lemma3.21/Theorem3.22, printed pp.83–89; complete direct discrete-rate equivalence.
