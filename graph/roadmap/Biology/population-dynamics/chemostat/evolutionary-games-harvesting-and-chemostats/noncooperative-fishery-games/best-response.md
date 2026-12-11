# Best-response effort in the two-fleet fishery game

For the other fleet's effort `e`, with
`A = r² P / (q C)`, `β = r / (q K) + e` and `s = √(β² + A / 27)`, it is Cardano's expression
`(A (β + s))^{1/3} - (A (s - β))^{1/3} - β` when `e < r (√(P / (q C)) - 1 / (q K))`, and `0`
otherwise (`x / 0 = 0`, `√x = 0` for `x < 0`; `^{1/3}` is `Real.rpow`).

## Sources

- Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2.
