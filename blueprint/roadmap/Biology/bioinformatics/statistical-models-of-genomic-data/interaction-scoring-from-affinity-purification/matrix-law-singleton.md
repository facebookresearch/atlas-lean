# Matrix Law singleton

Under `matrixLaw p counts`, the probability of a specified finite binary matrix is a
product over cells. A dropped cell of count `n` contributes `(1 - p)^n`; a retained cell
contributes `1 - (1 - p)^n`.
