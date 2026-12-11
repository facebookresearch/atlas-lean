# Cell Fraction

The cell fraction read off a measured allelic imbalance `d = |ΔBAF|` once the event type is
known (Jacobs et al. 2012, Supplementary Note, Table 1): `4 d / (1 + 2 d)` for a loss, `2 d` for a
copy-neutral loss of heterozygosity and `4 d / (1 - 2 d)` for a gain. With `μ₂ - μ₁ = 2 d` the
separation of the two heterozygote BAF bands `1/2 ± d`, these are the source's mosaic proportions
`2 (μ₂ - μ₁) / (1 + μ₂ - μ₁)`, `μ₂ - μ₁` and `2 (μ₂ - μ₁) / (1 - (μ₂ - μ₁))`. They are meant for
the imbalances the events produce at cell fractions in `[0, 1]`, `0 ≤ d ≤ 1/2` (`d ≤ 1/6` for a
gain); at `d = 1/2` the gain formula divides by zero, and Lean's `x / 0 = 0` makes it `0`.
