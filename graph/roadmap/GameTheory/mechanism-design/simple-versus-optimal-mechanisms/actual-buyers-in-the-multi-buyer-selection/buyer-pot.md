# Buyer Pot

`buyerPot r p` is `pricingPotential (fun _ => 1 - sellQuantile r p) p`, the single-buyer
potential `log (1 + p * sellQuantile r p / (1 - sellQuantile r p))` at price `p`.
