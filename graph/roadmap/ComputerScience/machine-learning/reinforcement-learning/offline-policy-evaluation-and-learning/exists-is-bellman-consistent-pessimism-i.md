# Bellman-consistent pessimism has a run iff its policy class and version spaces are nonempty

Let $S$ be a set of states, $A$ a finite set of actions, $\gamma$ and $\varepsilon$ real numbers,
$s_0 \in S$, $\Pi$ a finite set of stochastic policies, $\mathcal{F}$ a finite nonempty set of
functions $S \times A \to \mathbb{R}$ and $\mathcal{D}$ a dataset of $n$ tuples in
$S \times A \times \mathbb{R} \times S$, with the version spaces $\mathcal{F}_{\pi,\varepsilon}$
of `IsBellmanConsistentPessimism`. There are a policy $\hat\pi$ and maps
$\pi \mapsto f_{\pi,\min}$ and $\pi \mapsto f_{\pi,\max}$ forming a run of Bellman-consistent
pessimism if and only if $\Pi$ is nonempty and $\mathcal{F}_{\pi,\varepsilon}$ is nonempty for
every $\pi \in \Pi$. So the maximum over $\Pi$ of the pessimistic value and the minimum and the
maximum of $f \mapsto f(s_0, \pi)$ over each $\mathcal{F}_{\pi,\varepsilon}$, $\pi \in \Pi$,
which define the rule, are attained whenever $\Pi$ and these version spaces are nonempty.

## Sources

- derived here. T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, define the output by Eq. (3.2) and $f_{\pi,\min}$ and $f_{\pi,\max}$ after it (Section 3), by argmax and argmin over the finite classes of Section 2, without discussing an empty version space.
