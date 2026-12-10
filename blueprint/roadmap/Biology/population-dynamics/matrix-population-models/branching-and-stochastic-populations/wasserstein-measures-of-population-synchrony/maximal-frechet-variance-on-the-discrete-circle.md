# Maximal Frechet variance on the discrete circle

Periodic processes are often observed only as a cycle of finitely many equally long stages, a discrete circle. This page asks which population distribution over such a cycle of stages is the most asynchronous one, and what normalizing constant synchrony on it therefore uses.

For an integer $p\ge1$ let $S^1_p=\{0,\dots,p-1\}$ with the metric $d_p(x,y)=\min(|x-y|/p,1-|x-y|/p)$, let $\mathcal P(S^1_p)$ be the set of probability distributions on $S^1_p$, and let the uniform distribution give mass $1/p$ to each state. For $\pi\in\mathcal P(S^1_p)$ the generalized (Frechet) variance is $\operatorname{Var}(\pi)=\min_{\alpha\in S^1_p}\sum_{x\in S^1_p}d_p(x,\alpha)^2\,\pi(\{x\})$, and $\nu_p$ is the normalizer of synchrony on this space, $\nu_p=\sup_{\pi'\in\mathcal P(S^1_p)}\operatorname{Var}(\pi')^{1/2}$.

**Proposition.** On the discrete circle $\{0,\dots,p-1\}$ with $d_p(x,y)=\min(|x-y|/p,1-|x-y|/p)$, the uniform distribution also maximizes $\operatorname{Var}$, so $\nu_p^2=\frac1p\sum_{i=0}^{p-1}\min(i/p,1-i/p)^2$.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 6 (example "Discrete Circles (Uniform)"), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
