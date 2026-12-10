# Flip Perturb

Perturbation vector `b` for flipping gene `g` at state `y`: the row of the `g`-flipped
state in `Q` minus row `y` of `P`. With `a = Pi.single y 1`, `flipRow P Q g y` is the
rank-one update `P + vecMulVec a b`.
