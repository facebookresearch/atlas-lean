# Synchrony equals one exactly at Dirac masses

A measure of synchrony should read one for a population whose individuals all share one state and zero for the most spread-out population that the state space allows. This page asks which distributions have zero Frechet variance and what that means for the range and the extreme values of synchrony.

Let $(M,d)$ be a compact metric space of individual states with at least two points, let $\mathcal P(M)$ be the set of Borel probability measures on $M$, and let $\delta_\alpha$ be the point mass at $\alpha\in M$, the distribution of a perfectly synchronized population in which every individual is in state $\alpha$. For $\pi\in\mathcal P(M)$ the generalized (Frechet) variance and the synchrony are $\operatorname{Var}(\pi)=\inf_{\alpha\in M}\int_Md(x,\alpha)^2\,d\pi(x)$ and $F(\pi)=1-\operatorname{Var}(\pi)^{1/2}/\nu$, where $\nu=\sup_{\pi'\in\mathcal P(M)}\operatorname{Var}(\pi')^{1/2}$. A maximally asynchronous population is one whose distribution $\pi^*$ attains this supremum, $\operatorname{Var}(\pi^*)^{1/2}=\nu$.

**Proposition.** For $\pi\in\mathcal P(M)$, $\operatorname{Var}(\pi)=0$ iff $\pi=\delta_\alpha$ for some $\alpha$, so $F(\pi)=1$ exactly for a perfectly synchronized population, $F\in[0,1]$, and $F=0$ for a maximally asynchronous one.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 2 (Section 2.1), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
