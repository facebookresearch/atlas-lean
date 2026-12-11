# Lower semicontinuity of the superhedging price in the model

In the setting of the [one-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md), let $g$ be continuous. Then $\tilde P \mapsto \pi_{\tilde P}(g)$ is lower semicontinuous for weak convergence at every $P$, and it is continuous at $P$ if and only if $\pi_P(g) = \sup_{Q \in \mathcal M} E_Q[g]$.

## Depends on

- [One-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md)

## Proof route

If $P_N \Rightarrow P$, every point of a dense subset of the support of $P$ is approximated by support points of $P_N$ for large $N$, and the monotonicity of concave envelopes along increasing sets gives $\liminf_N \pi_{P_N}(g) \ge \pi_P(g)$. Measures with full support converge weakly to any $P$, and for them the superhedging price is the pathwise one, $\sup_{Q \in \mathcal M} E_Q[g]$; this gives the characterization of continuity.

## Sources

- J. Obłój and J. Wiesel, "Robust estimation of superhedging prices", *The Annals of Statistics* 49(1):508–530, 2021, <https://doi.org/10.1214/20-AOS1966>, read from arXiv:1807.04211v3, whose arXiv comment states that it merges the paper to appear in the journal with its online supplement: Section 2.2, Theorem 2.7; Appendix A, the proof of Theorem 2.7.
