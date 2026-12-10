# Maximal Frechet variance on the circle

Phases of a periodic process, such as the cell-division cycle, live on a circle. This page asks which population distribution on the circle is the most asynchronous one, and what normalizing constant synchrony on the circle therefore uses.

Let $S^1=[0,1)$ be the circle of circumference one with the arc-length metric $d(x,y)=\min(|x-y|,1-|x-y|)$, let $\mathcal P(S^1)$ be the set of Borel probability measures on $S^1$, and let $\pi^*$ be the uniform distribution, Lebesgue measure on $[0,1)$. For $\pi\in\mathcal P(S^1)$ the generalized (Frechet) variance is $\operatorname{Var}(\pi)=\inf_{\alpha\in S^1}\int_{S^1}d(x,\alpha)^2\,d\pi(x)$, and the normalizer of synchrony on the circle is $\nu=\sup_{\pi'\in\mathcal P(S^1)}\operatorname{Var}(\pi')^{1/2}$.

**Proposition.** On the circle of circumference one with arc-length metric, the uniform distribution is the unique maximizer of $\operatorname{Var}$, with $\operatorname{Var}=1/12$ and $\nu=\sqrt3/6$: for every $\pi\in\mathcal P(S^1)$, $\operatorname{Var}(\pi)\le\operatorname{Var}(\pi^*)=1/12$, with equality if and only if $\pi=\pi^*$, and hence $\nu=\sqrt{1/12}=\sqrt3/6$.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 5 and the calculation following it (example "The Circle"), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
