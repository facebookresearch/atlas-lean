# Events in turn

For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times `t`, a list
`L` of nodes and a state-time pair `xs`, the pair `L.foldl (step T F ε t) xs` reached from `xs`
by `step` at the events of `L` in turn.
