# Feasible instances of SURAROMU

Some cycle of the grid graph through the circle cell satisfies the rules: it uses white cells
only, exactly one cell of every gate lies on it, and in one of its two directions from the circle
cell every gate numbered `k` is the `k`-th gate passed. The circle cell, where the cycle starts
and ends, is counted twice, so a gate through it, which no well-formed instance has, is never
passed exactly once. Since `WellFormed` closes both ends of every gate with a black cell or the
frame, the loop then crosses every gate at a right angle and touches it nowhere else.
