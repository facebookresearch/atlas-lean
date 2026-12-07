# The fundamental groupoid

The fundamental groupoid of a topological space $X$ has the points of
$X$ as objects. An arrow from $x$ to $y$ is a path from $x$ to $y$ modulo
homotopy fixing both endpoints. Composition concatenates paths, the
identity is a constant path, and inversion reverses a path. A continuous
map acts by postcomposing paths, giving a functor from topological spaces
to groupoids.

## Sources

- The mathlib Community, [`FundamentalGroupoid.fundamentalGroupoidFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/Basic.lean#L317).
