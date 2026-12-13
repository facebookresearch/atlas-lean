# Bin Index

`binIndex g b y = sInf {i : ℕ | g y ≤ t_{i+1}}`, defined for every `g`,
`b` and `y`: when no threshold reaches `g y` the set is empty and the value
is `0` (for instance when `g y > 1`, as every threshold is at most `1`).
When `g` is a probability vector and `1 ≤ b`, the set is nonempty, and
`binIndex g b y` is its least element `i < b`: the 0-based index of the
adaptive bin containing `y`, which is `B_[0, t_1]` for `i = 0` and
`B_(t_i, t_{i+1}]` otherwise (`binIndex_spec`).
