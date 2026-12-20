# Longer documents score strictly lower when every factor is active

Fix a coefficient
`0 < w`, a term frequency `0 < tf`, a saturation parameter `0 < k`, a length-normalization
parameter `0 < b` and an average length `0 < avgLen`. If the length-normalization factor at
`d₁` is positive, `0 < bm25LengthNorm b d₁ avgLen`, and `d₁ < d₂`, then the score at document
length `d₂` is strictly less than the score at `d₁`.
