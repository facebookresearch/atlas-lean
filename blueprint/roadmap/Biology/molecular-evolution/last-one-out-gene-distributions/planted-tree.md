# Planted tree for the last-one-out gene model

A rooted tree with a stem edge above its
root and a label of type `α` on every edge: `leaf a` is a single leaf edge with label `a`, and
`node a k sub` is a stem edge with label `a` whose lower end is the root of the `k` planted trees
`sub 0, …, sub (k - 1)`, each attached by its own stem edge. Every `k` is allowed: `node a 1 sub`
is a stem edge above a single planted tree, and `node a 0 sub` is a stem edge with nothing below
it, whose lower end is no leaf, as the leaves are the lower ends of the `leaf` edges. In
`PlantedTree ℝ` the labels are the edge lengths.
