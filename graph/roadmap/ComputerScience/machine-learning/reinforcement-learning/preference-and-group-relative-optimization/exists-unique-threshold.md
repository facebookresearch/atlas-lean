# The threshold of the limit-policy operator

Let `Y` be a finite set, let
$r : Y \to \mathbb{R}$ be a reward, let `μ` be a probability distribution on `Y` and let `V` be a
real number with $V < V^\mu = \mathbb{E}_{y \sim \mu}[r(y)]$. Then there is exactly one real number
`τ` with $\sum_{y \in Y} (\mu(y)(r(y) - V) - \tau)^+ = V^\mu - V$, where $x^+ = \max(x, 0)$.

Theorem 4.2 assumes that `μ` has full support on `Y`. The threshold characterization proved here
also allows zero weights.

## Sources

- C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Theorem 4.2 (p. 5), where $\tau_{\mu,V}$ "is uniquely characterized by the constraint"; their proof shows it (Appendix A.1, p. 19).
