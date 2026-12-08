# Susceptible entries of the field

For parameters `P`, a prevalence map `r`, a state `x`
and a group `j`, the entry of `fieldOf P r x` at `Sum.inr j` is
`P.recruit j - (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) - P.mu * x (Sum.inr
j)`.
