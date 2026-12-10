# Memory-one payoffs are quadratic ratios, and best responses are candidates

There are
`4 × 4` matrices `Q, Q̄`, symmetric with zero diagonals, vectors `c, c̄` and constants `a, ā`,
all with entries in the integer polynomials in `q₁, …, q₄, R, S, T, P` (the variables
`Sum.inl 0, …, Sum.inl 3` and `Sum.inr 0, …, Sum.inr 3`), with `a = -P q₂ + P + T q₄` and
`ā = -q₂ + q₄ + 1`, such that the following hold for all real stage payoffs `R, S, T, P` (the
prisoner's dilemma inequalities are not needed). For `q = (q₁, q₂, q₃, q₄)` (`q 0, …, q 3`) and
`p ∈ ℝ⁴`, write `num_q(p) = ½ p Q pᵀ + c · p + a` and `den_q(p) = ½ p Q̄ pᵀ + c̄ · p + ā`, with
the coefficients evaluated at `q` and the payoffs.

1. For memory-one strategies `p, q ∈ [0, 1]⁴`, `den_q(p) ≠ 0` exactly when the outcome chain
   `M(p, q)` (`markovMatrix`) has a unique stationary distribution. If `den_q(p) ≠ 0`, the
   long-run payoff `u_q(p)` (`longRunPayoff`) and `v · (R, S, T, P)`, for every stationary
   distribution `v` of `M(p, q)`, equal `num_q(p) / den_q(p)`.
2. For memory-one strategies `p` and `q⁽¹⁾, …, q⁽ᴺ⁾` with every `den_{q⁽ⁱ⁾}(p) ≠ 0`, the average
   long-run payoff `(1/N) ∑ᵢ u_{q⁽ⁱ⁾}(p)` equals
   `(1/N) ∑ᵢ num_{q⁽ⁱ⁾}(p) / den_{q⁽ⁱ⁾}(p)`.
3. For memory-one opponents `q⁽¹⁾, …, q⁽ᴺ⁾`, if `p* ∈ [0, 1]⁴` is a local maximizer of
   `∑ᵢ u_{q⁽ⁱ⁾}` over `[0, 1]⁴`, as a best response is, and every chain `M(p*, q⁽ⁱ⁾)` has a
   unique stationary distribution, then `p*` is in the candidate set `S_q` (`candidateSet`).

## Sources

- N. E. Glynatsi and V. A. Knight, "Using a theory of mind to find best responses to memory-one strategies", Scientific Reports 10 (2020), 17287: Eqs. (2)–(3) (the setting), Theorem 1 with Eqs. (4)–(8) (item 1; the proof takes the coefficients of Eqs. (5)–(8)), Eq. (9) (item 2, as a sum of ratios rather than over a common denominator) and Theorem 2 with Eq. (11) (item 3, for best responses). The source states no uniqueness condition. That the denominator vanishes exactly when the stationary distribution is not unique is proved here: when it is nonzero, Press and Dyson's determinant formula fixes the stationary distribution; when it vanishes, the positive and negative parts of a null vector of their determinant's matrix give two.
