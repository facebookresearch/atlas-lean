# Is Shifted Softmax Evaluation

`IsShiftedSoftmaxEvaluation x k u gHat` holds when `gHat` is the output of the two-pass
shifted softmax with shift index `k` under relative errors at most `u`: there exist an order
of the indices other than `k` and errors `δsubᵢ, δexpᵢ, δaddᵢ, δdivᵢ, δden` of absolute value
at most `u` such that, with `zᵢ = (xᵢ - xₖ)(1 + δsubᵢ)` and `wᵢ = exp(zᵢ)(1 + δexpᵢ)`,
starting from `s = 0` and updating `s = (s + wᵢ)(1 + δaddᵢ)` along that order,
`d = (1 + s)(1 + δden)` is computed once and `gHatᵢ = (wᵢ / d)(1 + δdivᵢ)` for every `i`.
The exponential at `k` is rounded too, while the denominator uses the literal `1`. The
predicate allows any `k` and any order; the theorem below requires `k` to be a maximizer.

## Sources

- P. Blanchard, D. J. Higham and N. J. Higham, MIMS EPrint 2019.16, Algorithm 4.1, whose line 1 selects `a = xₖ = maxᵢ xᵢ` and whose lines 3–5 loop over `i = 1:n` and add the weight only for `i ≠ k`; the predicate generalizes this to any `k` and any order.
