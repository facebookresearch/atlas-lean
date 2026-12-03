# Finite relational structures

A finite `τ`-structure is a triple `(σ, n, Rs)` where `σ`
is the signature, `n` is the number of elements of the domain (identified with
`{0, …, n - 1}`), and `Rs` lists, for each symbol in order, the tuples of domain elements
satisfying its relation. Each tuple is a list of domain elements, one atomic constraint
`R(x₁, …, xᵣ)`; jointly they are the conjunction of atomic formulas forming the input.
