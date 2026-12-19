# Equivalent rewards induce the same exponentially tilted policy

Let $X$ be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, assigning to each prompt $x$ a probability distribution $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta$ a real number. For a reward $r : X \times Y \to \mathbb{R}$ let

$$Z_r(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}, \qquad \pi_r(y \mid x) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}}{Z_r(x)},$$

with the convention $t/0 = 0$, so that $\beta = 0$ gives $\pi_r = \pi_{\mathrm{ref}}$. If the rewards $r$ and $r'$ are [equivalent](equivalent-reward-functions.md), that is, $r(x,y) - r'(x,y) = f(x)$ for all $x$ and $y$ and some $f : X \to \mathbb{R}$, then

$$\pi_{r'}(y \mid x) = \pi_r(y \mid x) \qquad \text{for all } x \in X,\ y \in Y.$$

## Remarks

[Optimal policy of KL-regularized reward maximization](optimal-policy-of-kl-regularized-rewards.md) states that, under its assumptions (finite prompt and response sets, $\beta > 0$), $\pi_r(\cdot \mid x)$ is the unique maximizer of the KL-regularized reward objective at each prompt $x$.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Definition 1 and Lemma 2 (Section 5.1), with proof in Appendix A.5 of the supplementary material, stated there for the optimal policy of the KL-regularized objective, whose coefficient is $\beta$. [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
