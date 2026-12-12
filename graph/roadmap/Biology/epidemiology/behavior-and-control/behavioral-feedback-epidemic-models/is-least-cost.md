# The HJB solution is the value function

Under the hypotheses of `cost_feedback_eq`, with
continuous jump rates `q^x_{e,e'}` and an admissible Hamiltonian feedback on `[s, T]`, the value
`u(s, e)` is the least expected cost from time `s` in state `e` over all admissible strategies on
`[s, T]` and their state distribution flows started at the point mass at `e`; the feedback
attains it.

## Sources

- Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 2.6.
