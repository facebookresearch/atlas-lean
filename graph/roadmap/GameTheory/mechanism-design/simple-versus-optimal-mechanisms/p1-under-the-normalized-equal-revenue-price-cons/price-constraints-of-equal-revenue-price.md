# Price constraints of equal Revenue price

For a finite buyer set `t`, curves `r i` continuous on `[0, 1]` with `r i 0 ≥ 0`, and a
price `p > 1`, if the normalized anonymous-price receipt including an equal-revenue buyer
satisfies `p * (1 - (p / (p + 1)) * ∏ i ∈ t, (1 - sellQuantile (r i) p)) ≤ 1`, then
`sellQuantile (r i) p < 1` for every `i ∈ t` and `∑ i ∈ t, buyerPot (r i) p ≤ R p`.
