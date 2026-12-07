# Expected revenue gap from the lowest types' utilities

**Expected revenue gap from the lowest types' utilities** (algebraic helper). In the setting
of `integral_sum_payment_eq` (finitely many bidders with independent values, bidder `i`'s value
having a continuous positive density `f i` on `[a i, b i]`, `a i < b i`, integrating to `1`), let
`(p₂, x₂)` be Bayesian incentive compatible, with `p₂` measurable with values in `[0, 1]`. Let
`x₁` be a payment rule and `p₁` any rule such that the pair of interim rules
`(interimAlloc μ p₁ i, interimPayment μ x₁ i)` is incentive compatible on every `[a i, b i]`.
Here `interimAlloc μ p₁ i` is only the totalized integral (zero on a nonintegrable slice), not
assumed to be a probability; it is assumed to agree on `[a i, b i]` with the interim assignment of
`p₂`. As economic side conditions both payment rules are integrable jointly and at every legal
own-report slice. Then the expected revenues differ by the difference of the lowest types' total
utilities: `∫ ∑ᵢ x₁ - ∫ ∑ᵢ x₂ = ∑ᵢ U₂ᵢ(a i) - ∑ᵢ U₁ᵢ(a i)`.
