# Pairwise conditional independence in the Poisson Markov network

Let `V` be a finite
linearly ordered set, `θ : V → ℝ`, `Θ` a symmetric real `V × V` matrix whose weight is
summable, and `s ≠ t` two nodes. Under the joint law (`joint`), `X_s` and `X_t` are
conditionally independent given all other variables (`CondIndepGivenRest`) iff `Θ s t = 0`.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9): the pairwise model factors over the pairs with `θ_st ≠ 0`.
