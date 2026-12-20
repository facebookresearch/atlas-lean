# Measurable maps preserve equality in distribution

Let $S,T,E,D$ be measurable spaces, with measures $\mu$ on $S$ and $\nu$ on $T$.
Suppose $f : S \to E$ and $g : T \to E$ are
[equal in distribution](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md) under $\mu$ and $\nu$.
For any measurable map $u : E \to D$, the maps $u \circ f$ and $u \circ g$ are equal
in distribution under $\mu$ and $\nu$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ProbabilityTheory.IdentDistrib.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L106-L108) and
  [space and measure parameters](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L60-L79).
