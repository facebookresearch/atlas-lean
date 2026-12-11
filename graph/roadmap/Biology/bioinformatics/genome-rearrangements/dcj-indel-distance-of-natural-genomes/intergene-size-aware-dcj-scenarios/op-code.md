# Op Code

The code of one operation of a scenario, seven natural numbers. Kind `0` is a wDCJ on the
first genome and kind `1` a wDCJ on the second; both cut the adjacencies `ab` and `cd` and join
`ac`, of size `size₁`, and `bd`, of size `size₂` (`IsCodedWDCJ`). Kind `2` is an indel on the
first genome giving the adjacency `ab` the size `size₁`; then `c`, `d` and `size₂` are unused.
