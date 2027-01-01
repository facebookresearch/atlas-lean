# Risk

Expected major-outbreak risk for binomially many imported cases: `risk C θ R k` is the
expectation of `1 - z ^ i` over a count `i` with law `Bin(C, θ)`, where
`z = extinctionProb (nbOffspring R k)` is the extinction probability of one branch whose
offspring law is negative binomial with mean `R` and dispersion `k`. The epidemiological
interpretation assumes `R > 0` and `k > 0`.
