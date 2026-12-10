# Continuity of population synchrony

Synchrony assigns a number to each distribution of a population over a compact space of states. This page asks whether small changes in the population produce small changes in synchrony, and whether some distribution reaches the worst case that normalizes synchrony.

Let $(M,d)$ be a compact metric space of individual states with at least two points, and let $\mathcal P(M)$ be the set of Borel probability measures on $M$ with the weak* topology, in which $\pi_n\to\pi$ when $\int f\,d\pi_n\to\int f\,d\pi$ for every continuous $f:M\to\mathbb R$. For $\pi\in\mathcal P(M)$ the generalized (Frechet) variance and the synchrony are $\operatorname{Var}(\pi)=\inf_{\alpha\in M}\int_Md(x,\alpha)^2\,d\pi(x)$ and $F(\pi)=1-\operatorname{Var}(\pi)^{1/2}/\nu$, where $\nu=\sup_{\pi'\in\mathcal P(M)}\operatorname{Var}(\pi')^{1/2}$.

**Proposition.** $F$ is continuous on $\mathcal P(M)$ with the weak* topology; the supremum $\nu>0$ is attained.

## Expansion

Continuity follows from continuity of $(\pi,\alpha)\mapsto\int d(x,\alpha)^2d\pi$ and compactness.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 1 and the discussion after Definition 1 (Section 2), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
