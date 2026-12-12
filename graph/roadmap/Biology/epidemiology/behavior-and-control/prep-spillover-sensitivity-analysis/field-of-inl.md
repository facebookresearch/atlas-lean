# Infected entries of the field

For parameters `P`, a prevalence map `r`, a state `x` and
a group `j`, the entry of `fieldOf P r x` at `Sum.inl j` is
`(1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) - (P.mu + P.delta j) * x (Sum.inl
j)`.
