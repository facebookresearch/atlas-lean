# Synchrony is invariant under metric rescaling

The same state space can be measured in different units, for example a cycle in radians or in fractions of a cycle. This page asks how the synchrony of a population depends on such a choice of scale for the metric on its states.

Let $(M,d)$ be a compact metric space of individual states with at least two points and $\mathcal P(M)$ the set of Borel probability measures on $M$. For $\pi\in\mathcal P(M)$ the generalized (Frechet) variance and the synchrony computed with the metric $d$ are $\operatorname{Var}_{(M,d)}(\pi)=\inf_{\alpha\in M}\int_Md(x,\alpha)^2\,d\pi(x)$ and $F_{(M,d)}(\pi)=1-\operatorname{Var}_{(M,d)}(\pi)^{1/2}/\nu_{(M,d)}$, where $\nu_{(M,d)}=\sup_{\pi'\in\mathcal P(M)}\operatorname{Var}_{(M,d)}(\pi')^{1/2}$; $F_{(M,\lambda d)}$ is the same quantity computed with the metric $\lambda d$, $(\lambda d)(x,y)=\lambda\,d(x,y)$.

**Proposition.** Replacing $d$ by $\lambda d$, $\lambda>0$, leaves $F$ unchanged: $F_{(M,\lambda d)}(\pi)=F_{(M,d)}(\pi)$ for all $\pi\in\mathcal P(M)$.

## Expansion

Scale invariance is because numerator and normalizer scale by $\lambda$.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 3 (Section 2.2), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
