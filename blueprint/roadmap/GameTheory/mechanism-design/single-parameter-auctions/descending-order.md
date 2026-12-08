# The stable descending order of `v`

`descendingOrder v` is `Tuple.sort (fun i => -v i)`:
`v ∘ descendingOrder v` is nonincreasing (`antitone_comp_descendingOrder`), and buyers with equal
values keep their index order, since `Tuple.sort` is stable (`Tuple.isStable_sort`). Other orders
`σ` with `v ∘ σ` nonincreasing differ from it only among equal values; the results below hold for
each of them.
