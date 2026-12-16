# Group estimate as the population advantage of the empirical distribution

Let `r` be a
reward `X → Y → ℝ` with `r x` measurable, `y : ι → Y` a finite group of `G = card ι` responses to
the prompt `x`, and `ε : ℝ`. The group estimate `Â_i` of the rewards `r(x, y_j)` is the population
advantage `A(x, y_i)` of the family that gives every prompt the empirical distribution
`(1 / G) ∑_j δ_{y_j}` of the responses: the group mean and the empirical variance with divisor `G`
are the integral and Mathlib's variance of the reward under that distribution.

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*, ICLR 2026, Section 2, which estimates the advantage from a group with the empirical mean and standard deviation of its rewards in place of the population ones; it fixes no divisor and does not state this identity.
