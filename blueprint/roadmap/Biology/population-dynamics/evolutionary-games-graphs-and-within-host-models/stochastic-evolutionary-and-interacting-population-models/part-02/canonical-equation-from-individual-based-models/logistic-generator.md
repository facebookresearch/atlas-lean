# Logistic Generator

The generator (2.4) of Baar, Bovier and Champagnat (arXiv:1505.02421) with mutation law
`M(x,dh) = ∑_{h=-A}^{A} p(x,h) δ_h`: `L F(μ) = K ∫ [(1 - u m(x)) b(x) (F(μ + K⁻¹δ_x) - F(μ)) + u
m(x) b(x) ∑_{h=-A}^{A} p(x,h) (F(μ + K⁻¹δ_{x+σh}) - F(μ)) + (d(x) + ∫ c(x,y) μ(dy))
(F(removeIndividual K μ x) - F(μ))] μ(dx)`, the three terms being clone births, mutant births and
deaths.
