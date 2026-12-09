# Step

One clock transition of an `n`-bit register, with coordinate `0` the output end.
Addition of `Bool`s is XOR; the empty tap sum is `false`. Each cell except the last copies its
next higher neighbour; the last cell receives the XOR of the old tapped bits.
