# Bernoulli Kullback–Leibler divergence

For reals `a` and `b`,
`bernoulliKL a b = a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))`, the expression written
`KL(a ‖ b)` for Bernoulli(`a`) and Bernoulli(`b`). Lean conventions: `x / 0 = 0` and
`Real.log 0 = 0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.4, equation (4) (the case `a = 1/2`).
