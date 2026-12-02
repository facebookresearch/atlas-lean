# The chase of a tableau query

**The chase of a tableau query** (Definition 8.4.5). For a finite input attribute type
`A` and finite sets `F` of functional and `J` of join dependencies with every `j ∈ J` over
the input schema (`j.IsOver Finset.univ`), with linearly ordered variables where the fd rule
keeps the smaller variable, `chase F J hJ q` is the result of a terminal chasing sequence of
`q` by `F` and `J`; by `chase_eq_of_isTerminal` it is the result of every such sequence,
which is why all terminal results are equal rather than merely isomorphic.
