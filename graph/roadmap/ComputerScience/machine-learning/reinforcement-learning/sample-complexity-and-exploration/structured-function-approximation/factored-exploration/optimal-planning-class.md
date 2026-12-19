# Optimal planning class

Let $\mathcal M$ be a finite class of finite-horizon contextual decision processes on common contexts $\mathcal X$ and a common finite nonempty action set $\mathcal A$. For each $M\in\mathcal M$, take its optimal action value $Q_M$ and the deterministic greedy policy $\pi_M$ determined by $Q_M$. The maximizer is chosen as a function of the vector $Q_M(x,\cdot)$, with the same choice on ties across the profiles being compared.

The optimal planning operator sends $M$ to $(Q_M,\pi_M)$. The function class $\mathrm{OP}(\mathcal M)$ consists of the $Q_M$ and $\pi_M$ so obtained, with a policy evaluated at $(x,a)$ as the probability it assigns to $a$ at $x$. Both functions are computed in $M$, not in the unknown environment.

## Depends on

- [Model of a finite-horizon contextual decision process](../../contextual-decision-process.md)
- [Optimal action value of a model of a contextual decision process](../../opt-action-value.md)
- [Optimal policy of a model of a contextual decision process](../../is-optimal-policy.md)

## Proof depends on

None.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §§2.1–2.2, footnote 4, and Appendix C.2.2, footnote 14.
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), §2.2, including footnote 4.
