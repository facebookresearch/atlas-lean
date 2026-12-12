# Runs of Bellman-consistent pessimism

Let $S$ be a set of states, $A$ a finite set of
actions, $\gamma$ and $\varepsilon$ real numbers, $s_0 \in S$, $\Pi$ a finite set of stochastic
policies, $\mathcal{F}$ a finite nonempty set of functions $S \times A \to \mathbb{R}$, and
$\mathcal{D} = ((s_i, a_i, r_i, s'_i))_{i < n}$ a dataset of $n$ tuples in
$S \times A \times \mathbb{R} \times S$. For $f : S \times A \to \mathbb{R}$ and a policy $\pi$
write $f(s', \pi) = \sum_{a' \in A} \pi(a' \mid s')\, f(s', a')$. The empirical squared loss and
the empirical Bellman error are

$$
\mathcal{L}(f', f, \pi; \mathcal{D}) = \frac{1}{n} \sum_{i < n}
  \big(f'(s_i, a_i) - r_i - \gamma f(s'_i, \pi)\big)^2,
\qquad
\mathcal{E}(f, \pi; \mathcal{D}) = \mathcal{L}(f, f, \pi; \mathcal{D}) -
  \min_{f' \in \mathcal{F}} \mathcal{L}(f', f, \pi; \mathcal{D}),
$$

where the sum is empty and $\mathcal{L} = 0$ for the empty dataset, $n = 0$. The version space of
$\pi$ is $\mathcal{F}_{\pi,\varepsilon} = \{f \in \mathcal{F} : \mathcal{E}(f, \pi; \mathcal{D})
\le \varepsilon\}$. A policy $\hat\pi$ and two maps $\pi \mapsto f_{\pi,\min}$ and
$\pi \mapsto f_{\pi,\max}$ from policies to functions $S \times A \to \mathbb{R}$ form a run of
Bellman-consistent pessimism when $\hat\pi \in \Pi$; for every $\pi \in \Pi$, $f_{\pi,\min}$ and
$f_{\pi,\max}$ lie in $\mathcal{F}_{\pi,\varepsilon}$ and respectively minimize and maximize
$f \mapsto f(s_0, \pi)$ over $\mathcal{F}_{\pi,\varepsilon}$; and $\hat\pi$ maximizes over
$\pi \in \Pi$ the pessimistic value $f_{\pi,\min}(s_0, \pi)$, the minimum of $f(s_0, \pi)$ over
$\mathcal{F}_{\pi,\varepsilon}$:

$$
\hat\pi \in \operatorname*{arg\,max}_{\pi \in \Pi}\ \min_{f \in \mathcal{F}_{\pi,\varepsilon}}
  f(s_0, \pi),
\qquad
f_{\pi,\min} \in \operatorname*{arg\,min}_{f \in \mathcal{F}_{\pi,\varepsilon}} f(s_0, \pi),
\qquad
f_{\pi,\max} \in \operatorname*{arg\,max}_{f \in \mathcal{F}_{\pi,\varepsilon}} f(s_0, \pi).
$$

Every maximizer and every minimizer may be chosen: no tie is broken, and the values of the two
maps at policies outside $\Pi$ play no role. The width of the version space of $\pi$ is
$\Delta f_\pi = f_{\pi,\max} - f_{\pi,\min}$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, Section 3, Eqs. (3.1) and (3.2) and the definitions of $f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$ after them, which write argmax and argmin and do not say how ties are broken or what happens when a version space is empty. The setting of its Section 2 has finitely many states and actions, finite classes $\Pi$ and $\mathcal{F}$, rewards in $[0, R_{\max}]$, $\gamma \in [0, 1)$, functions of $\mathcal{F}$ with values in $[0, V_{\max}]$ and data of $n$ independent tuples with $r_i = R(s_i, a_i)$.
