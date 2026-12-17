# Steps of the reverse search for dense modules, with their operation counts

For weights
`W : V → V → ℝ` on the finite linearly ordered nodes `V`, a threshold `θ` and a module
`U : Finset V`, `denseModuleSearch W θ U` lists the steps of the depth-first traversal from `U`,
each a value with an operation count in Cslib's cost monad `TimeM`. For each node `v ∉ U`, in
increasing order, the traversal runs `candidateTest W θ U v`, which takes `t` operations. If it
returns `true`, the step is `some (insert v U)` with count `t`: the traversal outputs
`insert v U`, and the steps of `denseModuleSearch W θ (insert v U)` follow. Otherwise the step is
`none` with count `t`: the candidate `insert v U` is rejected.

## Sources

- E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009), 933–940, Algorithm 1, the traversal, whose output is restricted there to the locally maximal modules.
