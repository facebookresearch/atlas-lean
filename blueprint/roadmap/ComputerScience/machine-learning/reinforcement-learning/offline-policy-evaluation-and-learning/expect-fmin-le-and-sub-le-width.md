# Bellman-consistent pessimism bounds values from below and regret by the width

Let $M$
be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
$R(s, a)$ and transition probabilities $P(s' \mid s, a)$, and let $0 \le \gamma < 1$. For a
stochastic policy $\pi$ let $V^\pi$ be its value, the unique solution of
$V^\pi(s) = \sum_a \pi(a \mid s) \big(R(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')\big)$,
let $Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')$ be its action value, and
let $J(\pi) = V^\pi(s_0)$ be its value at a state $s_0$, its expected discounted return from
$s_0$: `tendsto_mrpValue` writes $V^\pi$ as the sum of the series
$\sum_{t \ge 0} \gamma^t (P^\pi)^t r^\pi$, where $P^\pi$ is the transition matrix and $r^\pi$
the expected reward of $\pi$. Let $\hat\pi$ and the maps $\pi \mapsto f_{\pi,\min}$ and
$\pi \mapsto f_{\pi,\max}$ form a run of Bellman-consistent pessimism
(`IsBellmanConsistentPessimism`) with this $\gamma$ and $s_0$, a finite set $\Pi$ of
stochastic policies, a finite nonempty set $\mathcal{F}$ of functions $S \times A \to \mathbb{R}$,
a dataset $\mathcal{D}$ of $n$ tuples in $S \times A \times \mathbb{R} \times S$ and a threshold
$\varepsilon$. If $Q^\pi \in \mathcal{F}_{\pi,\varepsilon}$ for every $\pi \in \Pi$, then for
every $\pi \in \Pi$

$$
f_{\pi,\min}(s_0, \pi) \le J(\pi)
\qquad\text{and}\qquad
J(\pi) - J(\hat\pi) \le \Delta f_\pi(s_0, \pi),
$$

where $f(s_0, \pi) = \sum_a \pi(a \mid s_0)\, f(s_0, a)$, the pessimistic value
$f_{\pi,\min}(s_0, \pi)$ is the minimum of $f(s_0, \pi)$ over $\mathcal{F}_{\pi,\varepsilon}$, and
$\Delta f_\pi = f_{\pi,\max} - f_{\pi,\min}$ is the width of $\mathcal{F}_{\pi,\varepsilon}$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6. Section 3 states both clauses: its opening describes the rule as computing a lower bound on the value of each policy, and the paragraph after the definitions of $f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$ states that if $Q^\pi$ lies in $\mathcal{F}_{\pi,\varepsilon}$ for all $\pi \in \Pi$, then $\Delta f_\pi(s_0, \pi)$ bounds the regret $J(\pi) - J(\hat\pi)$ against every $\pi$, by an easy argument of its analysis. Appendix B.1 writes that argument out at the threshold $\varepsilon_r$, with the best approximation $f_\pi$ of $Q^\pi$ in $\mathcal{F}$ in each version space and the realizability error $\varepsilon_{\mathcal{F}}$ of its Assumption 1: Lemma B.2 bounds $\min_{f \in \mathcal{F}_{\pi,\varepsilon_r}} f(s_0, \pi)$ by $J(\pi) + \sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$, after which the source calls the optimization objective a valid lower bound of $J(\pi)$; Lemma B.3 is the matching bound $\max_{f \in \mathcal{F}_{\pi,\varepsilon_r}} f(s_0, \pi) \ge J(\pi) - \sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$; and the end of the proof of Theorem 3.1 gives $J(\pi) - J(\hat\pi) \le f_{\pi,\max}(s_0, \pi) - f_{\pi,\min}(s_0, \pi) + 2\sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$. This theorem is that argument with $Q^\pi$ itself in every version space, so that no term in $\varepsilon_{\mathcal{F}}$ remains. The source's $J(\pi)$ is the expected discounted return of $\pi$ from $s_0$.
