# Receipt change when replacing one buyer's curve

Let `rr : Fin N → ℝ → ℝ` and `f : ℝ →
ℝ` be concave and continuous on `[0, 1]` with nonnegative values at `0`. In the original
instance the buyers' values are independent with laws `valueLaw (rr i)`. In the replacement
instance they are again independent, with buyer `k` now having law `valueLaw f` and all other
laws unchanged. Replacing buyer `k`'s curve by `f` changes the expected anonymous-pricing
receipt at price `p` by `p * (∏ i ∈ univ.erase k, (1 - sellQuantile (rr i) p)) * (sellQuantile f
p - sellQuantile (rr k) p)`.
