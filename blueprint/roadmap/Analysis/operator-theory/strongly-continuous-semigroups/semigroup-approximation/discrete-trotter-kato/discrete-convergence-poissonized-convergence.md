# Discrete convergence implies convergence of its Poissonization

On a real or complex Banach space, if V_n^floor(a_nt)x→T(t)x uniformly on compact time intervals for every x, where V_n are linear contractions, T is a C0 contraction semigroup and a_n>0 tend to infinity, then exp(t a_n(V_n-I))x→T(t)x with the same uniformity.

## Proof sketch

Use the Poisson weights with mean a_nt to average V_n^j at time j/a_n. On |j/a_n-t|≤δ, the error is bounded by the known discrete error up to T+1 and the uniform-continuity modulus of T(·)x. The complementary weights sum to at most T/(a_nδ²) by the centered second moment, and the error there is at most2||x||. Choose δ first and then n.

## Depends on

- [Poissonization of a discrete contraction](poissonized-contraction-generator.md)
- [Strongly continuous operator semigroups](../../strongly-continuous-semigroup.md)

## Proof depends on

- [Moments of the exponential Poisson weights](poisson-exponential-weights.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Read exponential weights and bounds of Lemma3.21/Theorem3.22; complete direct converse via the same second-moment estimate.
