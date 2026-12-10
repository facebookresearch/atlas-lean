# Test Adjacency

The augmented adjacency lists for successor lists `L`, perturbation `P`, initial
states `A`, and targets `T`. The super-source (`inr false`) has edges to the states of
`A` overwritten by `P`; each state has the successors listed by `L` whose destinations
agree with `P`, followed by an edge to the super-sink (`inr true`) exactly when it lies
in `T`. The super-sink has no successors.
