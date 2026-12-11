# Optimal screening profit is continuous and robust to small type perturbations

In [joint screening with known marginals](joint-screening-with-known-marginals.md), call $\pi, \pi' \in \Delta(\Theta)$ *$\delta$-close* if $\Theta$ can be partitioned into disjoint measurable sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta, \theta'$ lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$. Then:

1. for a screening environment $(\Theta, X, u)$ with $\Theta$ and $X$ finite, the maximum expected payment is a continuous function of $\pi \in \Delta(\Theta)$;
2. for a fixed environment $(\Theta, X, u)$ and every $\epsilon > 0$ there is $\delta > 0$ such that for every mechanism $(x, t)$ there is a mechanism $(\tilde x, \tilde t)$ with $\tilde t(\theta') > t(\theta) - \epsilon$ whenever $d(\theta, \theta') < \delta$, and $\mathbb{E}_{\pi'}[\tilde t] > \mathbb{E}_\pi[t] - \epsilon$ whenever $\pi$ and $\pi'$ are $\delta$-close.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.2, with the proof in the Appendix, and Lemma 4.3, due to Madarász and Prat (2012).
