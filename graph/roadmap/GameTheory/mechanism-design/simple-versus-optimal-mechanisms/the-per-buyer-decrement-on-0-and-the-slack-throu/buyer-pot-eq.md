# Buyer Pot eq'

For any curve `r : ℝ → ℝ` and real `p`, `buyerPot r p = Real.log (1 + p * (1 - (1 -
sellQuantile r p)) / (1 - sellQuantile r p))`.
