# Inconsistency of pairwise convex surrogates for ranking

Convex pairwise surrogates for ranking with pairwise preference losses are inconsistent in general, since minimizing the true risk is NP-hard, and many standard pairwise surrogates fail even in low-noise settings.

**Theorem (Duchi–Mackey–Jordan; Calauzènes–Usunier–Gallinari).** Fix $m$ items. A query $q$ comes with a random weighted preference graph $G$ on the items, with expected weights $a_{ij}=\mathbb E[G_{ij}\mid q]\ge0$; the ranking loss of a permutation $\sigma$ is $\sum_{i,j}G_{ij}\mathbf 1\{\sigma(i)>\sigma(j)\}$, and a score vector $s\in\mathbb R^m$ induces the ranking by sorting. A surrogate $\varphi(s,G)$ is consistent if minimizing its conditional risk $\mathbb E[\varphi(s,G)\mid q]$ always yields scores whose induced ranking minimizes the expected ranking loss. Then:

1. no convex surrogate of the form $\varphi(s,G)=\sum_{i,j}h_{ij}(G)\,\phi(s_i-s_j)$ with $\phi$ convex and $h_{ij}\ge0$ is consistent for all distributions of $G$, and minimizing the expected ranking loss is NP-hard in general (it contains minimum feedback arc set);
2. even restricted to distributions whose expected preference graph $(a_{ij})$ is a DAG with a low-noise condition, standard pairwise convex surrogates such as $\phi(z)=(1-z)_+$, $e^{-z}$ and $\log(1+e^{-z})$ are inconsistent;
3. more generally, for ranking evaluation measures such as the expected rank utility or average precision, no convex surrogate defined on score vectors in $\mathbb R^m$ is calibrated.

## Expansion

Define preference graphs, the expected pairwise loss and consistency. For part 1 reduce minimum feedback arc set to risk minimization and construct a distribution where the convex surrogate's minimizer orders items against the optimal ranking. For part 2 build explicit low-noise DAG examples and compute the minimizers of the convex pairwise risk. For part 3 use a calibration-dimension style argument on the trigger sets of the evaluation measure.

## Depends on

- [FEEDBACK ARC SET is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/feedback-arc-set/feedback-arc-set-np-complete.md)

## Proof depends on

- [FEEDBACK ARC SET is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/feedback-arc-set/feedback-arc-set-np-complete.md)

## Sources

- J. C. Duchi, L. W. Mackey and M. I. Jordan, *On the consistency of ranking algorithms*, Proceedings of the 27th International Conference on Machine Learning (2010), main inconsistency results (Sections 3–4). [https://icml.cc/Conferences/2010/papers/421.pdf](https://icml.cc/Conferences/2010/papers/421.pdf)
- C. Calauzènes, N. Usunier and P. Gallinari, *On the (non-)existence of convex, calibrated surrogate losses for ranking*, Advances in Neural Information Processing Systems 25 (2012), main theorems. [https://proceedings.neurips.cc/paper_files/paper/2012/hash/50f3f8c42b998a48057e9d33f4144b8b-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2012/hash/50f3f8c42b998a48057e9d33f4144b8b-Abstract.html)
