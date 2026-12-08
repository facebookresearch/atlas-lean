# Model of a finite-horizon contextual decision process

Let $\mathcal{X}$ be a set of
contexts partitioned into levels $\mathcal{X}_1, \dots, \mathcal{X}_{H+1}$, where a context $x$
lies in $\mathcal{X}_{\ell + 1}$ for $\ell = \mathrm{level}(x) \in \{0, \dots, H\}$, and let
$\mathcal{A}$ be a set of actions. A model $M = (R, P)$ of a contextual decision process on
$(\mathcal{X}, \mathcal{A})$ consists of
* an initial distribution $P_0$, a probability mass function on $\mathcal{X}$ supported on
  $\mathcal{X}_1$;
* for each context $x$ and action $a$, a transition law $P_{x,a}$, a probability mass function
  on $\mathcal{X}$, supported on $\mathcal{X}_{\ell + 2}$ when $x \in \mathcal{X}_{\ell + 1}$ with
  $\ell < H$;
* for each context $x$ and action $a$, a reward law $R(x, a)$, a probability measure on
  $\mathbb{R}$ giving probability $1$ to $[0, 1]$.

On the last level $\mathcal{X}_{H+1}$ there is no restriction on the destination level of a
transition; the conditions on the reward laws still apply.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, which also assume that the total reward is at most $1$ almost surely.
