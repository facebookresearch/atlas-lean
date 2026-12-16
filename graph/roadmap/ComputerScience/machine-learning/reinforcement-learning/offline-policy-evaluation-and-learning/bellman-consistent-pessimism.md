# Bellman-consistent pessimism

Use the setting of the [Bellman-consistent distribution-shift coefficient](bellman-consistent-distribution-shift.md): a discounted [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md) with finite state set $S$, finite action set $A$, transition probabilities $P(\cdot\mid s,a)$, rewards $R(s,a)\in[0,R_{\max}]$, discount $\gamma\in[0,1)$ and initial state $s_0$; $V_{\max}=R_{\max}/(1-\gamma)$; a finite nonempty set $\Pi$ of stochastic policies $S\to\Delta(A)$; and a finite nonempty set $\mathcal F$ of functions $S\times A\to[0,V_{\max}]$. For a function $f$ on $S\times A$ and a policy $\pi$, write $f(s,\pi)=\sum_{a}\pi(a\mid s)f(s,a)$. Let $n\ge1$, let $\mu$ be a [probability distribution](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $S\times A$, and let $\mathcal D=\big((s_i,a_i),s_i'\big)_{i=1}^n$ be a dataset with positive probability under the law in which the pairs $(s_i,a_i)$ are independent with law $\mu$ and each $s_i'$ is drawn from $P(\cdot\mid s_i,a_i)$; each entry stands for the tuple $(s_i,a_i,R(s_i,a_i),s_i')$, repeated entries counted with multiplicity.

**Empirical Bellman error.** For functions $f,f'$ on $S\times A$ and $\pi\in\Pi$ let

$$
\mathcal L(f',f,\pi;\mathcal D)=\frac1n\sum_{i=1}^n\big(f'(s_i,a_i)-R(s_i,a_i)-\gamma f(s_i',\pi)\big)^2,
\qquad
\mathcal E(f,\pi;\mathcal D)=\mathcal L(f,f,\pi;\mathcal D)-\min_{f'\in\mathcal F}\mathcal L(f',f,\pi;\mathcal D),
$$

and, for a threshold $\varepsilon$, let the version space of $\pi$ be $\mathcal F_{\pi,\varepsilon}=\{f\in\mathcal F:\mathcal E(f,\pi;\mathcal D)\le\varepsilon\}$.

**Bellman-consistent pessimism.** Let $\varepsilon>0$ and suppose that every version space $\mathcal F_{\pi,\varepsilon}$, $\pi\in\Pi$, is nonempty. Then:

1. for every $\pi\in\Pi$ and $f\in\mathcal F$, the minimum of $\mathcal L(f',f,\pi;\mathcal D)$ over $f'\in\mathcal F$ is attained at some $g\in\mathcal F$, and $\mathcal E(f,\pi;\mathcal D)=\mathcal L(f,f,\pi;\mathcal D)-\mathcal L(g,f,\pi;\mathcal D)$;
2. for every $\pi\in\Pi$ there are $f_{\pi,\min},f_{\pi,\max}\in\mathcal F_{\pi,\varepsilon}$ with $f_{\pi,\min}(s_0,\pi)\le f(s_0,\pi)\le f_{\pi,\max}(s_0,\pi)$ for every $f\in\mathcal F_{\pi,\varepsilon}$, and their difference is the width $\Delta f_\pi=f_{\pi,\max}-f_{\pi,\min}$;
3. there is a policy $\hat\pi\in\Pi$ with $f_{\pi,\min}(s_0,\pi)\le f_{\hat\pi,\min}(s_0,\hat\pi)$ for every $\pi\in\Pi$.

The minimizers, maximizers and $\hat\pi$ may break ties arbitrarily. The rule that returns $\hat\pi$ is Bellman-consistent pessimism.

## Remarks

The source's claims beyond the statement above. When $\mathcal F$ is approximately complete, $\mathcal E(f,\pi;\mathcal D)$ is an estimate of the squared Bellman error $\|f-\mathcal T^\pi f\|_{2,\mu}^2$ (Xie, Cheng, Jiang, Mineiro and Agarwal, 2021, §3). With the threshold $\varepsilon_r$ of the [regret bound](bellman-consistent-pessimism-regret-bound.md), Theorem A.1 bounds $\mathcal E(f_\pi,\pi;\mathcal D)$ by $\varepsilon_r$ for every $\pi\in\Pi$, where $f_\pi$ minimizes over $\mathcal F$ the largest squared Bellman error $\|f-\mathcal T^\pi f\|_{2,\nu}^2$ over admissible distributions $\nu$ (Xie, Cheng, Jiang, Mineiro and Agarwal, 2021, Appendix A, Theorem A.1). If $Q^\pi\in\mathcal F_{\pi,\varepsilon}$ for every $\pi$, the score $\min_{f\in\mathcal F_{\pi,\varepsilon}}f(s_0,\pi)$ is a lower confidence bound on the return $J(\pi)$, and the regret $J(\pi)-J(\hat\pi)$ against any comparator $\pi$ is at most the width $\Delta f_\pi(s_0,\pi)$ (Xie, Cheng, Jiang, Mineiro and Agarwal, 2021, §3). The pessimism is applied only at the initial state and only among Bellman-consistent functions, unlike pointwise penalties, and the source describes the rule as information-theoretic: it evaluates every policy in $\Pi$ (Xie, Cheng, Jiang, Mineiro and Agarwal, 2021, §3).

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), pp. 6683–6694. [arXiv:2106.06926v6](https://arxiv.org/abs/2106.06926v6), §2 (setting, finite classes) and §3, Eqs. (3.1)–(3.2) and the definitions of $f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$; Appendix A, Theorem A.1; the numbering matches the [conference version](https://proceedings.neurips.cc/paper/2021/file/34f98c7c5d7063181da890ea8d25265a-Paper.pdf).
