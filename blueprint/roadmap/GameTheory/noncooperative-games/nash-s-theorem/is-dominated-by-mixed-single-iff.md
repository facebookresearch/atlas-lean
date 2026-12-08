# Pure domination is mixed domination by a point mass

The predicates
`StrategicGame.IsStrictlyDominatedByMixed`, `StrategicGame.IsWeaklyDominatedByMixed` and
`StrategicGame.IsEpsilonStrictlyDominatedByMixed` formalize strict, weak and ε-strict domination in
a finite cost-minimization game. For `q = StdSimplex.single b`, they specialize to the corresponding
comparisons with the pure strategy `b`, including weak domination's strict witness. The same
specialization holds relative to arbitrary opponent restrictions `R`; the unrestricted case takes
every `R j` to be `Set.univ`. Finiteness is explicit, and nonemptiness is supplied by `G`.

## Sources

- Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues", in Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, §§1.3.1 and 1.3.4. The uniform margin and opponent restrictions are the refinements of the mixed-domination definition stated here.
