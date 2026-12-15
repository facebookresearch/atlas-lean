# The pseudocount-smoothed ratio lies in `(0, 1)`

With the numerator `k = |D ∩ A|` and the
denominator `n = |D ∪ A|` of the intron Jaccard index of `j` and a pseudocount `α > 0`, the ratio
`(k + α) / (n + 2α)`, whose logit FRASER 2.0 feeds to its denoising autoencoder, lies strictly
between `0` and `1`, also when `n = 0`, so its logit is defined.
