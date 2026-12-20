# Agnostic list replicability number

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. For a probability measure $D$ on $X\times\{0,1\}$ write $e_D(h)=D\{(x,y):h(x)\ne y\}$ for the error of a binary hypothesis $h$ and $e_D^*=\inf_{h\in H}e_D(h)$, with $\inf\varnothing=+\infty$.

The **agnostic list replicability number** $\mathrm{LR}_{\mathrm{agn}}(H)$ is the least nonnegative integer $L$ with the following property, or $+\infty$ if none exists. For each $\varepsilon\in(0,+\infty]$ there is a family $(A_n)_{n\ge0}$ of deterministic rules mapping $n$ labelled examples to binary hypotheses on $X$. For every $\delta\in(0,+\infty]$ some nonnegative integer $n$ works for every $D$: there are $L$ binary hypotheses $h_1,\ldots,h_L$ on $X$, chosen for $D$, with

$$
e_D(h_i)\le e_D^*+\varepsilon\quad(1\le i\le L),\qquad
D^n\{S:A_n(S)\in\{h_1,\ldots,h_L\}\}\ge\max(1-\delta,0).
$$

The hypotheses may repeat and need not belong to $H$. For $L=0$ the event is empty. The lower bound is zero for $\delta\ge1$, including $+\infty$. The sample has product law $D^n$, with the empty sample for $n=0$. Measures of arbitrary sets mean outer measures. On a countable $X$ with measurable singletons all these sets are measurable. For $H=\varnothing$ the error bound is automatic. If $X=\varnothing$, there is no $D$ and the least list size is zero.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `agnosticListReplicabilityNumber` and `IsAgnosticListReplicable`: the minimum and its list condition with excess error for every distribution.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.3, Definitions 4 and 5, and §3.4, pp. 5 and 9 (not read; unverified): the realizable list notions and the question of agnostic stability, not this definition. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
