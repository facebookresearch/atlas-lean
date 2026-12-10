# Number of sites up to and including the first indel

`neutralDistance X ω = intergapLength X 0 ω + 1`: the number of sites from
site `0` up to and including the first indel. On paths with no indel its value is
`1`, since `intergapLength` defaults to `0`; `geometric_intergap_lengths` states that
such paths have probability zero under its hypotheses.
