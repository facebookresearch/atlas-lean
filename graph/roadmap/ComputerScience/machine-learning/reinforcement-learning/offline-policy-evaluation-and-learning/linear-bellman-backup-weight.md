# Linear representation and weight bound for a Bellman backup

In the linear MDP of Jin, Yang and Wang, fix any constant $V_{\max}>0$ and any measurable $V:S\to[0,V_{\max}]$. For each stage $h\in\{1,\ldots,H\}$ define

$$
w_h(V)=\theta_h+\int_S V(x')\,d\mu_h(x'),
$$

integrating separately against the $d$ signed measures. Then for every state $x$ and action $a$,

$$
(\mathbb B_h V)(x,a)=\phi(x,a)^\top w_h(V),
\qquad \|w_h(V)\|_2\le (1+V_{\max})\sqrt d.
$$

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)

## Proof depends on

None.

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Definition 4.3; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.1) to (E.3), Lemma E.1 (first bound). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), Appendix B.2, Lemma B.1.
