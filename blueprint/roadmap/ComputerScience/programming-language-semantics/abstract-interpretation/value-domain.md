# Value Domain

A non-relational value domain for IMP values: a complete lattice `V` of abstract values with
a Galois connection `alpha`/`gamma` to sets of natural numbers, whose bottom element concretizes
to the empty set, together with a sound abstract constant for every `n`, meaning
`n ∈ gamma (const n)`, and three sound binary operations (addition, truncated subtraction and
multiplication), each monotone in both abstract arguments. A binary operation is sound when,
applied to abstract values containing `m` and `n`, it gives an abstract value containing the
result of the concrete operation on `m` and `n`.
