# Synchrony of a population distribution

Populations of individuals, such as cells in their division cycle, parasites in their developmental cycle or organisms in a habitat, are spread over a space of states. This page defines a number that measures how close such a population is to having all of its individuals in the same state.

**Definition.** Let $(M,d)$ be a compact metric space of individual states (cell-cycle phases, developmental stages, positions) with at least two points, let $\mathcal P(M)$ be the set of Borel probability measures on $M$, let $\delta_\alpha$ be the point mass at $\alpha\in M$, and let $\pi\in\mathcal P(M)$ be the distribution of a population over $M$. The generalized (Frechet) variance and the synchrony of $\pi$ are

$$\operatorname{Var}(\pi)=\inf_{\alpha\in M}\int_Md(x,\alpha)^2\,d\pi(x)=\inf_{\alpha\in M}W_2(\pi,\delta_\alpha)^2,\qquad F(\pi)=1-\frac{\operatorname{Var}(\pi)^{1/2}}{\nu},\quad \nu=\sup_{\pi'\in\mathcal P(M)}\operatorname{Var}(\pi')^{1/2},$$

where $W_2$ is the Wasserstein-2 distance, $W_2(\pi,\mu)^2=\inf_{\gamma}\int_{M\times M}d(x,y)^2\,d\gamma(x,y)$, with the infimum over couplings $\gamma$ of $\pi$ and $\mu$ (probability measures on $M\times M$ with marginals $\pi$ and $\mu$); $1-F(\pi)$ is the asynchrony.

## Expansion

$\operatorname{Var}$ is the squared $W_2$ distance from $\pi$ to the nearest Dirac mass, so synchrony measures how far the population is from all individuals sharing one state, normalized by the worst case on the same state space. On the circle the classical mean-resultant-length measures (Kuramoto order parameter) do not extend to stage-structured or non-cyclic state spaces; this definition does, and it can be computed exactly for empirical distributions on finite metric spaces and on the circle.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Definition 1 (Section 2), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
