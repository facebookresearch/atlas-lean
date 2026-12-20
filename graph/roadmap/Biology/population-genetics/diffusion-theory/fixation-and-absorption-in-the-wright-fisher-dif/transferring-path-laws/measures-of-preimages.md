# Equal laws give equal measures of preimages

Let $S,T,E$ be measurable spaces, with measures $\mu$ on $S$ and $\nu$ on $T$.
Suppose $f : S \to E$ and $g : T \to E$ are
[equal in distribution](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md) under $\mu$ and $\nu$.
For every measurable set $B \subseteq E$,

$$
\mu(f^{-1}(B)) = \nu(g^{-1}(B)).
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ProbabilityTheory.IdentDistrib.measure_mem_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L125-L128) and
  [space and measure parameters](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L60-L79).
