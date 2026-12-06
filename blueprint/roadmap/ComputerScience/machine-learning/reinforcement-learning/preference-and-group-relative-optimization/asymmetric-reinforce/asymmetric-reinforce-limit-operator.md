# Limit-policy operator of asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward and let $V \in \mathbb{R}$ be a baseline. For a policy $\mu$, a probability distribution on $Y$, with expected reward $V^\mu = \mathbb{E}_{y \sim \mu}[r(y)] > V$, let $\tau_{\mu,V}$ be the real number uniquely characterized by

$$\sum_{y \in Y} \bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+ = V^\mu - V,$$

where $x^+ = \max(x, 0)$. The operator $\mathcal{T}_V$ maps $\mu$ to the policy

$$(\mathcal{T}_V \mu)(y) = \frac{\bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+}{V^\mu - V} \qquad (y \in Y).$$

## Remarks

*The source.* Arnal and coauthors write: "Let $V < V^\mu$, and let us define $\mathcal{T}_V$ the operator that takes as input a behavior policy and returns the limit policy of the AsymRE algorithm (as defined in Theorem 4.2), i.e.: $(\mathcal{T}_V \mu)(y) = \pi^*_{\mu,V}(y) \propto (\mu(y)(r(y) - V) - \tau_{\mu,V})^+$ for all $y \in Y$. Note that this limit policy does not depend on the choice of initial policy $\pi_0$." (Section 4, p. 5). The limit policy and $\tau_{\mu,V}$ are those of the first case of their Theorem 4.2: "If $V < V^\mu$, then $\pi^*_{\mu,V}$ is defined by $\pi^*_{\mu,V}(y) = \frac{(\mu(y)(r(y) - V) - \tau_{\mu,V})^+}{V^\mu - V}$, where $\tau_{\mu,V}$ is uniquely characterized by the constraint $\sum_{y \in \mathcal{Y}} (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ = V^\mu - V$, and $x^+ = \max(x, 0)$." (p. 5). Their proof of Theorem 4.2 shows that the constraint characterizes $\tau_{\mu,V}$ uniquely (Appendix A.1, p. 19). The expected reward is $V^\pi \overset{\mathrm{def}}{=} \mathbb{E}_{y \sim \pi}[r(y)]$, their equation (2) (p. 3).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
