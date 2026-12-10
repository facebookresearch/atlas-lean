# Submodularity is monotonicity of singleton deficits

For a type `A` with decidable
equality and a real function `f` on finite subsets of `A`, `f` is submodular if and only if, for
each `x : A`, the deficit `f S + f {x} - f (insert x S)` is monotone under inclusion on the
finite sets `S` not containing `x`. This deficit is the singleton value minus the gain from
adding `x` to `S`.
