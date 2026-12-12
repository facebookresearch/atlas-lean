# Cells with an infinite line of descent

`immortalCount N₀ b d t ω` is the number of cells
`c` alive at time `t` such that for every `s ≥ t` some cell `c'` with `IsDescendant c c'` is
alive at time `s` (`0` if there are infinitely many).
