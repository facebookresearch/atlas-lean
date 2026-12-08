# Leaf Law

The Cavender–Farris–Neyman leaf-state distribution `𝓓_l[T]`: a uniform state in
`{-1, +1}` (here `Bool`) at the root of `T.left`, and the state at the root of `T.right` drawn
by `edgeStep` across the edge of weight `T.len`; each side's leaves then take their states
from `rtreeLeafLaw`, drawn independently.
