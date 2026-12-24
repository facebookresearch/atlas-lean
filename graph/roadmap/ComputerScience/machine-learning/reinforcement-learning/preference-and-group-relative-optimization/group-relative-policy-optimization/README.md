# Group relative policy optimization

Group relative policy optimization (GRPO) replaces a learned value baseline by statistics of a group of responses to the same prompt. This folder covers the group-relative advantage and its zero-variance convention, the clipped GRPO objective, a policy improvement lower bound for the population objective, an off-policy reading of group-relative REINFORCE, and the gradient bias that response-dependent weights create on shared prefixes.

- [Outcome Token Advantage](outcome-token-advantage.md)
- [Group-relative advantage](group-relative-advantage.md)
- [GRPO clipped surrogate objective](grpo-clipped-surrogate-objective.md)
- [Unclipped GRPO objective](unclipped-grpo-objective.md)
- [Gap between the GRPO objective and the reward gain](grpo-objective-gap.md)
- [GRPO reward improvement per prompt](grpo-improvement-per-prompt.md)
- [On-policy GRPO reward improvement](on-policy-grpo-improvement.md)
- [GRPO reward improvement averaged over prompts](grpo-improvement-averaged-over-prompts.md)
- [Group-relative REINFORCE as a gradient step on a consistency loss](group-relative-reinforce-as-a-loss-gradient.md)
- [Shared-prefix gradients under group weights](shared-prefix-gradients-under-group-weights.md)

## Reading the reward bounds

The bounds use population statistics under the sampling policy, not estimates from a finite
group. Let $0<\varepsilon\le 3/4$ be the constant added to the reward variance. For a binary
reward with success probability $p$ under the sampling policy at a prompt, the weight on the
candidate's total variation distance from that policy, apart from the factor $2$, is

$$
\frac{1-\sqrt{p(1-p)+\varepsilon}}{\sqrt{p(1-p)+\varepsilon}}.
$$

For small positive $\varepsilon$ this weight can be large near $p=0$ and $p=1$.
Mroueh et al. relate this dependence on the prompt and policy to filtering prompts, and
contrast it with the [Trust-region policy improvement bound](../trust-region-and-clipped-surrogates/trust-region-policy-improvement-bound.md).
Their argument uses the standardized reward rather than state visitation distributions.
They use Pinsker's inequality to motivate a constraint on relative entropy and then the
[GRPO clipped surrogate objective](grpo-clipped-surrogate-objective.md). The bounds concern
the unclipped objective without a relative entropy penalty.

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*][mroueh2026grpo], ICLR 2026, §§2–3, pp. 2–3, for the two kinds of advantage; §3.1, pp. 4–5, for binary rewards, filtering and the comparison with trust regions; §3.2, p. 5, for the constrained and clipped objectives.

[mroueh2026grpo]: https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf
