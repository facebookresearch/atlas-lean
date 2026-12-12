# Count Law

`countLaw N N₁ N₀ μ q γ f₀ = Measure.map (sampleCounts N N₁ N₀) P`, where `P` is the
product `(Measure.pi fun _ : Fin N => trioLaw μ q γ f₀).prod
((Measure.pi fun _ : Fin N₁ => caseControlLaw q γ f₀ true).prod
(Measure.pi fun _ : Fin N₀ => caseControlLaw q γ f₀ false))`. Under the probability bounds
`q < 1`, `μ ≤ 1/2`, `0 < γ`, `0 < f₀ < 1` and `γ * f₀ < 1`, this is the law of the counts of
independently sampled trios, cases and controls; at `q = 1` a factor with positive sample size is
the zero measure.
