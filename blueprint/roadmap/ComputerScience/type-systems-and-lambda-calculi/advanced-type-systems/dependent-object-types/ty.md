# Ty

Types of `D_{<:}`: the top type `⊤` (`top`), the bottom type `⊥` (`bot`), type
declarations `{A : S .. U}` bounded below by `S` and above by `U` (`typDecl`), path types
`x.A` selecting the single type label `A` of variable `x` (`path`; the label is fixed, so
it is not stored), and dependent function types `∀(x : S) U` (`all`), with the bound
variable as index `0` in `U`.
