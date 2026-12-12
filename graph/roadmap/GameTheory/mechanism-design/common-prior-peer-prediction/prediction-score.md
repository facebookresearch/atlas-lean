# Prediction Score

The prediction score `∑ k, x̄_k * log (y_k / x̄_k)` of the forecast `y` (Prelec 2004,
Eq. (2)), computed as the extended-real expected logarithmic score of `y` under the frequencies
`freq` minus the finite term `∑ k, freq k * log (freq k)`. The definition accepts arbitrary
vectors. When `freq` is a probability distribution it is `⊥` if `y k = 0` for some `k` with
`freq k > 0` (`predictionScore_eq_bot`). When every entry of `freq` and `y` is strictly positive it
equals the real sum `∑ k, freq k * log (y k / freq k)` (`predictionScore_of_pos`), which is the
source's prediction score when `freq` are the answer frequencies and `y` is a probability
vector.
