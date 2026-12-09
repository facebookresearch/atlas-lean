# Limit-policy operator of asymmetric REINFORCE

Let `Y` be a finite set, let
$r : Y \to \mathbb{R}$ be a reward and let $V \in \mathbb{R}$ be a baseline. For a policy `μ`, a
probability distribution on `Y`, with expected reward $V^\mu = \mathbb{E}_{y \sim \mu}[r(y)] > V$,
let $\tau_{\mu,V}$ be the real number uniquely characterized by
$\sum_{y \in Y} (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ = V^\mu - V$, where $x^+ = \max(x, 0)$. The
operator $T_V$ maps `μ` to the policy
$(T_V \mu)(y) = (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ / (V^\mu - V)$ for $y \in Y$.

## Remarks

The source's claims beyond the statement above. That $\tau_{\mu,V}$ is uniquely characterized by its constraint, which the source states in its Theorem 4.2 (p. 5) and proves in Appendix A.1 (p. 19), is the page [The threshold of the limit-policy operator](../exists-unique-threshold.md).

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
