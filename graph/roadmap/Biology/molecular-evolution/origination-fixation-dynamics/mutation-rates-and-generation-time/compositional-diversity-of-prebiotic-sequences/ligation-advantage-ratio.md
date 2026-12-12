# Ligation Advantage Ratio

The ligation advantage ratio `R` (the ratio `p_high / p_low` of Derr et al.
2012): `diverseLigationProb N p₁ p₂ / repetitiveLigationProb N p₁ p₂`, that is
`(1 - (1 - p₁ * p₂) ^ N) / (p₁ * (1 - (1 - p₂) ^ N))`, with Lean's convention
`x / 0 = 0`.
