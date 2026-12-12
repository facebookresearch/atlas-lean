# Pricing Potential

The potential `log(1 + p (1 - F(p)) / F(p))` of a left CDF `F` at a price `p`, from Lemma 5 of
Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763. Lean's `x / 0 = 0` makes it `0` where `F(p) = 0`.
