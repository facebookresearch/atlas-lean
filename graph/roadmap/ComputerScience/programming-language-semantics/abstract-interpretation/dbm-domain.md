# Domain of a difference-bound matrix

Given a square matrix `m` of bounds in `WithTop R`,
where `R` is an additive commutative group equipped with a linear order, its domain is the set
of assignments `s` with `↑(s j - s i) ≤ m i j` for every ordered pair of indices `i, j`. This
includes a diagonal constraint for each index, and top entries impose no constraint. The index
type need not be finite; `Fin n` gives the finite-variable case, with no constraints when `n = 0`.
(Miné, *The Octagon Abstract Domain*, Sections III.A and III.D.)
