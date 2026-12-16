# Limit-policy operator of asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward and let $V \in \mathbb{R}$ be a baseline. For a policy $\mu$, a probability distribution on $Y$, with expected reward $V^\mu = \mathbb{E}_{y \sim \mu}[r(y)] > V$, let $\tau_{\mu,V}$ be the real number uniquely characterized by

$$\sum_{y \in Y} \bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+ = V^\mu - V,$$

where $x^+ = \max(x, 0)$. The operator $\mathcal{T}_V$ maps $\mu$ to the policy

$$(\mathcal{T}_V \mu)(y) = \frac{\bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+}{V^\mu - V} \qquad (y \in Y).$$

## Remarks

The source's claims beyond the statement above. For $V < V^\mu$, Arnal and coauthors (Section 4, p. 5) let $\mathcal{T}_V$ send a behavior policy to the limit policy that the AsymRE algorithm reaches by their Theorem 4.2, $(\mathcal{T}_V \mu)(y) = \pi^*_{\mu,V}(y) \propto (\mu(y)(r(y) - V) - \tau_{\mu,V})^+$ for every $y \in Y$, and point out that this limit is the same whatever initial policy $\pi_0$ is used. The first case of their Theorem 4.2 (p. 5) gives, for $V < V^\mu$, $\pi^*_{\mu,V}(y) = \frac{(\mu(y)(r(y) - V) - \tau_{\mu,V})^+}{V^\mu - V}$, with $x^+ = \max(x, 0)$ and $\tau_{\mu,V}$ the unique number satisfying $\sum_{y \in \mathcal{Y}} (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ = V^\mu - V$; its proof (Appendix A.1, p. 19) obtains the uniqueness of $\tau^*$ from the requirement $\sum \pi^*(y) = 1$. Their equation (2) (p. 3) sets $V^\pi \overset{\mathrm{def}}{=} \mathbb{E}_{y \sim \pi}[r(y)]$.

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
