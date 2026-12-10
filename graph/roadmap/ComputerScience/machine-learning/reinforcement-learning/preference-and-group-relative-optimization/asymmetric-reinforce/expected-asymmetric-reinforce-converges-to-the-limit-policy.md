# Expected asymmetric REINFORCE on softmax logits converges to the limit policy

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward, let the behavior policy $\mu$ have support $Y$, that is $\mu(y) > 0$ for every $y \in Y$, and let $V$ be a baseline with $V < V^\mu = \mathbb{E}_{y \sim \mu}[r(y)]$. Consider the [softmax policy](../../natural-policy-gradient/softmax.md) representation $\pi(y) = e^{l(y)} / \sum_{y'} e^{l(y')}$ on $Y$, whose parameters are the logits $\{l(y)\}_{y \in Y}$, and the [expected asymmetric REINFORCE](expected-asymmetric-reinforce.md) algorithm with respect to the logits: starting from logits $l_0$, with initial policy $\pi_0$, it moves the logits by gradient ascent in the expected AsymRE direction with learning rate $\eta$,

$$l_{t+1} = l_t + \eta \, \mathbb{E}_{y \sim \mu}\bigl[\nabla_l \log \pi_{l_t}(y) \, (r(y) - V)\bigr],$$

with successive iterates $\pi^t_{\mu,V}$, the softmax policies of the logits $l_t$. If $0 < \eta < 1/(V^\mu - V)$, then $\pi^t_{\mu,V}(y)$ converges, as $t \to \infty$ and for every $y \in Y$, to the limit distribution

$$\pi^*_{\mu,V}(y) = \frac{\bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+}{V^\mu - V},$$

the policy $\mathcal{T}_V \mu$ given by the [limit-policy operator](asymmetric-reinforce-limit-operator.md), where $\tau_{\mu,V}$ is [uniquely characterized](../exists-unique-threshold.md) by $\sum_{y \in Y} \bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+ = V^\mu - V$ and $x^+ = \max(x, 0)$.

## Remarks

*The source.* Arnal and coauthors state: "Theorem 4.2. [Analysis of expected AsymRE for tabular softmax policies] Let $Y$ be a finite set, $\mu$ be some behavior policy whose support is $Y$, and consider a softmax policy representation $\pi(y) \overset{\mathrm{def}}{=} e^{l(y)} / \sum_{y'} e^{l(y')}$ on $Y$, where the logits $\{l(y)\}_{y \in Y}$ are the policy parameters. We consider the expected AsymRE algorithm with respect to the logits initialized at some $\pi_0$ with successive iterates $\pi^t_{\mu,V}$ and learning rate $\eta$ as per Definition 4.1. Then the AsymRE algorithm converges to a limit distribution $\pi^*_{\mu,V}$. The baseline parameter $V$ controls the nature of the limit distribution: If $V < V^\mu$, then $\pi^*_{\mu,V}$ is defined by $\pi^*_{\mu,V}(y) = \frac{(\mu(y)(r(y) - V) - \tau_{\mu,V})^+}{V^\mu - V}$, where $\tau_{\mu,V}$ is uniquely characterized by the constraint $\sum_{y \in \mathcal{Y}} (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ = V^\mu - V$, and $x^+ = \max(x, 0)$." (Section 4, p. 5). The theorem goes on with the cases $V = V^\mu$ and $V > V^\mu$, which the statement leaves out.

*The learning rate.* The printed statement fixes no learning rate, and Definition 4.1 gives none. The hypothesis $0 < \eta < 1/(V^\mu - V)$ comes from the proof, which ends its passage "From gradient flow to gradient ascent" with: "As a consequence, as long as $\eta < 1/b = 1/(V^\mu - V)$, the gradient ascent converges to the same point as the gradient flow." (Appendix A.1, p. 20).

## Depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Expected asymmetric REINFORCE](expected-asymmetric-reinforce.md)
- [Limit-policy operator of asymmetric REINFORCE](asymmetric-reinforce-limit-operator.md)
- [The threshold of the limit-policy operator](../exists-unique-threshold.md)
- [Softmax policy](../../natural-policy-gradient/softmax.md)

## Proof depends on

- [Expected asymmetric REINFORCE](expected-asymmetric-reinforce.md)
- [Limit-policy operator of asymmetric REINFORCE](asymmetric-reinforce-limit-operator.md)

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, the passage of Appendix A.1 on the learning rate on p. 17, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
