# Neutral Distance

`neutralDistance X ω = intergapLength X 0 ω + 1`: the number of sites from
site `0` up to and including the first indel. On paths with no indel its value is
`1`, since `intergapLength` defaults to `0`; these paths have probability zero
under the hypotheses of `neutral_overhang_bounds`.
