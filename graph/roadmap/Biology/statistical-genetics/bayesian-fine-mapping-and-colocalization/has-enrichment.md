# Has Enrichment

The per-SNP prior `P` follows ENLOC's logistic enrichment model with real parameters `α₀` and `α₁`: for each molecular-trait indicator `d`, the marginal `molecularMass P d` is positive and the conditional complex-trait probability `conditionalComplex P d` equals `sigmoid (α₀ + α₁ d)`, with `d` read as 0 or 1.
