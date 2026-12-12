# Change of measure for visit counts in the two-state MDP

Let $M'$ be the [merged two-state MDP](lower-bound-mdps-for-a-given-diameter.md) with $kA'$ actions and parameters $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$, run for $T$ steps from $s_\circ$ by a deterministic learning algorithm, one whose action at each step is a function of the observations so far, hence, the rewards being determined by the states, of the state sequence so far. Write $s = (s_1, \dots, s_{T+1}) \in \{s_\circ, s_p\}^{T+1}$ for the observed state sequence.

**Lemma.** Let $f : \{s_\circ, s_p\}^{T+1} \to [0, B]$ be any function of the state sequence. For every action $a \in \{1, \dots, kA'\}$,

$$
\mathbb E_a[f(s)] \le \mathbb E_{\mathrm{unif}}[f(s)] + \frac B2 \cdot \frac{\varepsilon}{\sqrt\delta} \sqrt{2\,\mathbb E_{\mathrm{unif}}[N_\circ^*]},
$$

where $\mathbb E_a$ is the expectation when $a$ is the good action, $\mathbb E_{\mathrm{unif}}$ the expectation when no action is good, and $N_\circ^*$ is the number of steps $t \le T$ at which $s_t = s_\circ$ and the action $a$ is chosen.

## Remarks

The source's claims beyond the statement above. Lemma 13 is stated "for any $0 \le \delta \le \frac12$, any $0 \le \varepsilon \le 1 - 2\delta$, and any $a \in \{1, \dots, kA'\}$" (Section 6, p. 1585); at $\delta = 0$ its factor $\varepsilon/\sqrt\delta$ is undefined, and the lemma is stated above for $\delta > 0$.

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)

## Proof depends on

- [Csiszár–Kullback–Pinsker inequality for strictly positive distributions](../../../../../InformationTheory/information-inequalities/csiszar-kullback-pinsker.md)
- [Chain rule for the relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)
- [Quadratic bound on a two-point relative entropy](binary-relative-entropy-quadratic-bound.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, Lemma 13, p. 1585, and Appendix E, pp. 1596–1598, its proof: Pinsker's inequality for the laws of the state sequence, (49), the chain rule (50), the per-step relative entropy (51), and Lemma 20. Both laws give positive probability to every state sequence that starts in $s_\circ$ and probability $0$ to the others, as every transition probability of $M'$ lies in $(0, 1)$.
