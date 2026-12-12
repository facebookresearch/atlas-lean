# Offer Prob High

`offerProbHigh μ₂ = (1 - Real.exp (-μ₂)) / μ₂`, using totalised real division. For
`μ₂ > 0` this is the high-application offer probability in Kircher (2009), equation (4).
At zero this function returns 0; the paper defines the probability there to be 1.
