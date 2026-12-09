# Derivations relative to an algebra map

For an internal ring map `φ : A ⟶ B` between
commutative ring objects, make `B` an `A`-module through `φ`, with `x • b = φ(x) * b`. An arrow
`ev : A ⊗ P ⟶ B` satisfies the Leibniz rule for this module iff
`ev (x * y, p) = ev (x, p) * φ(y) + φ(x) * ev (y, p)` at all generalized arguments.
