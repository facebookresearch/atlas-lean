# Hsic

For real `n × n` matrices `K, L`, the score is `tr(K H L H) / (n - 1)²`, where `H` is
the centering matrix. For `2 ≤ n` and positive semidefinite Gram matrices this is empirical HSIC.
Otherwise the score need not be nonnegative. It is zero for `n = 0` (empty trace) and `n = 1`
(totalized division by zero).
