# Change of measure for visit counts in the two-state MDP

Let $M'$ be the [merged two-state MDP](lower-bound-mdps-for-a-given-diameter.md) with $kA'$ actions and parameters $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$, run for $T$ steps from $s_\circ$ by a deterministic [learning algorithm](../regret-against-optimal-average-reward.md), one whose action at each step is a function of the observations so far. Write $s = (s_1, \dots, s_{T+1}) \in \{s_\circ, s_p\}^{T+1}$ for the observed state sequence.

**Lemma.** Let $f : \{s_\circ, s_p\}^{T+1} \to [0, B]$ be any function of the state sequence. For every action $a \in \{1, \dots, kA'\}$,

$$
\mathbb E_a[f(s)] \le \mathbb E_{\mathrm{unif}}[f(s)] + \frac B2 \cdot \frac{\varepsilon}{\sqrt\delta} \sqrt{2\,\mathbb E_{\mathrm{unif}}[N_\circ^*(a)]},
$$

where $\mathbb E_a$ is the expectation when $a$ is the good action, $\mathbb E_{\mathrm{unif}}$ the expectation when no action is good, and $N_\circ^*(a)$ is the number of steps $t \le T$ with $s_t = s_\circ$ at which $a$ is chosen.

## Remarks

The source's claims beyond the statement above. Lemma 13 is stated "for any $0 \le \delta \le \frac12$, any $0 \le \varepsilon \le 1 - 2\delta$, and any $a \in \{1, \dots, kA'\}$" (Section 6, p. 1585).

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

- [Pinsker's inequality for probability measures](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Chain rule for the relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)
- [Quadratic upper bound on the binary relative entropy](../../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy-quadratic-upper-bound.md)

## Expansion

The proof (Appendix E) bounds $\mathbb E_a[f(s)] - \mathbb E_{\mathrm{unif}}[f(s)]$ by Pinsker's inequality for the laws of the state sequence, expands their relative entropy over the steps by the chain rule (50), and bounds each step by Lemma 20. The chain rule of the graph gives $D(\mu \otimes \kappa \,\|\, \mu \otimes \eta)$; that on a finite space this equals $\sum_x \mu(x)\, D(\kappa(x) \,\|\, \eta(x))$ has no page in the graph, and a good expansion adds one.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, Lemma 13, p. 1585, and Appendix E, pp. 1596–1598, its proof: Pinsker's inequality for the laws of the state sequence, (49), the chain rule (50), the per-step relative entropy (51), and Lemma 20.
