# Encode

The vector encoding a candidate `(x, y, u, v)`. It splits each payoff level into positive and
negative parts and adds slacks `u - (Ay)ᵢ` and `v - (Bᵀx)ⱼ`. If the candidate solves the support
system, the encoded vector is nonnegative.
