# Bounded oriented sorting with fixed labels

`r` compares the current positions of labels,
`t` their target positions, and `s` gives their current signs. A weakly increasing coloring
of the current order by `0,1,2` cuts it into three consecutive pieces. Only the middle piece
is reversed and sign-flipped, including when it has one entry. An empty middle piece pads a
sorting sequence to the budget `k`. The final signs may be positive or dotted.
