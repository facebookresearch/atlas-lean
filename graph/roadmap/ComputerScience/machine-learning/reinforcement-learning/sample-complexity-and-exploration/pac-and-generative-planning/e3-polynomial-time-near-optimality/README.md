# Performance guarantees of the E3 algorithm

Pages on the two performance criteria of Kearns and Singh's Theorem 3 for their E3 algorithm (Explicit Explore or Exploit), and on the simulation lemma for $T$-step returns that their analysis uses. For the discounted criterion, with payoffs in $[0, R_{\max}]$ and a fixed payoff bound, the guarantee bounds, over $T$ steps, the return of the policy output at the state where the learner stops. The average-return criterion concerns the payoffs actually received over a whole run, compared with the best asymptotic average return of the policies that mix within a given time.

- [Simulation lemma for T-step returns with payoff errors](simulation-lemma-with-payoff-errors.md)
- [E3 guarantee for the discounted return](discounted-return-guarantee.md)
- [E3 guarantee for the average return](average-return-guarantee.md)

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Theorem 3 (Section 5, pp. 216–217) and its proof (Sections 5.2–5.5, pp. 218–228).
