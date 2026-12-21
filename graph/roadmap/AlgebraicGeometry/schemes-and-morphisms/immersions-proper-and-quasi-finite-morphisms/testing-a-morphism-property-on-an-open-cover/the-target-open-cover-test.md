# The target open cover test

Let $P$ be a property of scheme morphisms that is local for the Zariski topology on the target. Given a scheme map $f:X→Y$ and an open cover $(U_i→Y)_{i∈I}$, $f$ has $P$ if and only if every projection $X×_Y U_i→U_i$ has $P$. Here $I$ indexes the cover and the projection is the restriction of $f$ to that chart.

Source: Mathlib, [`AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Basic.lean#L162 "AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover").
