# Well-formed input contexts

`WellFormed A m` holds when `1 ≤ m` and `A`
contains exactly one hole `k` for each `k ≤ m`: the hole list has no duplicates
and its finset is `Finset.Icc 1 m`.
