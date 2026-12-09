# Binomial expectations of nondecreasing functions are nondecreasing in `p`

If
`h k ≤ h (k + 1)` for every `k < n`, then
`p ↦ ∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j` is monotone on `[0, 1]`: the binomial laws
increase in the usual stochastic order as the success probability increases.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, a proof step of Theorem 5 (Section 5.2), whose coupling orders binomial variables with ordered success probabilities; derived here from Abel summation and the monotonicity of the upper tails (`ProbabilityTheory.monotoneOn_binomTail`).
