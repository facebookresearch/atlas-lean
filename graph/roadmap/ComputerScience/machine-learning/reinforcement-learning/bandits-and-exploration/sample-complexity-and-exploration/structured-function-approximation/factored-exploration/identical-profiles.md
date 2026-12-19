# The two planted-path families give identical profiles

Fix an integer $d>2$, $H=d+2$, a true path $p\in\{-1,1\}^d$ and a sequence $a=(a_1,\ldots,a_d)$ of signs, followed by any actions at levels $H-1$ and $H$. In $P^p$ and $\widetilde P^p$ this sequence gives the same rewards and, at each visited level, the same profiles for $\mathrm{OP}(\mathcal M)$ and $\mathrm{OP}(\widetilde{\mathcal M})$, respectively. Match candidates by their path $q\in\{-1,1\}^d$ and use the same greedy policy selection.

Explicitly, in either run the candidate $q$ has the following optimal action values at the visited states:

- At $1\le h\le d$, the value for action $b\in\{-1,1\}$ is $1$ if $(a_1,\ldots,a_{h-1},b)=(q_1,\ldots,q_h)$ and $0$ otherwise.
- At $H-1$, the value for either action is $1$ if $a=q$ and $0$ otherwise.
- At $H$, the value for either action is the final reward, $1$ if $a=p$ and $0$ otherwise, independently of $q$.

## Depends on

- [Factored decision processes with a planted path](planted-path-family.md)
- [Model-free access through function profiles](model-free-access.md)
- [Optimal planning class](optimal-planning-class.md)
- [Optimal action value of a model of a contextual decision process](../../opt-action-value.md)
- [Optimal policy of a model of a contextual decision process](../../is-optimal-policy.md)

## Proof depends on

None.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, Appendix C.2.2, including footnote 14.
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), Appendix C.2.2, including footnote 14.
