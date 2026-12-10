# Synchrony under approximation of states

In experiments the true state of an individual is often seen only through a coarser observation, such as a stage on a grid or a morphological class. This page asks how far the synchrony of the observed population can be from the synchrony of the true population.

Let $(M,d)$ be a compact metric space of true individual states with at least two points, $\mathcal P(M)$ the set of Borel probability measures on $M$ and $\pi\in\mathcal P(M)$ the distribution of the population. For a compact space $(Y,d)$ the generalized (Frechet) variance and the synchrony are $\operatorname{Var}_{(Y,d)}(\pi)=\inf_{\alpha\in Y}\int_Yd(x,\alpha)^2\,d\pi(x)$ and $F_{(Y,d)}(\pi)=1-\operatorname{Var}_{(Y,d)}(\pi)^{1/2}/\nu_{(Y,d)}$, where $\nu_{(Y,d)}=\sup_{\pi'\in\mathcal P(Y)}\operatorname{Var}_{(Y,d)}(\pi')^{1/2}$ (and $F_{(Y,d)}=1$ when $Y$ is a single point). Here $X\subset M$ is the set of observable states with the restricted metric, $g:M\to X$ is the observation, $\varepsilon\ge0$, and $g_*\pi\in\mathcal P(X)$ is the distribution of observations, $g_*\pi(E)=\pi(g^{-1}(E))$. The Wasserstein-2 distance is $W_2(\pi,\mu)^2=\inf_{\gamma}\int_{M\times M}d(x,y)^2\,d\gamma(x,y)$ over couplings $\gamma$ of $\pi$ and $\mu$.

**Proposition.** If $X\subset M$ is compact and $g:M\to X$ is measurable with $d(x,g(x))\le\varepsilon$ for all $x$, then $|F_{(M,d)}(\pi)-F_{(X,d)}(g_*\pi)|\le3\varepsilon/\nu_{(M,d)}$.

## Expansion

Approximability rests on the coupling bound $W_2(\pi,g_*\pi)\le\varepsilon$ and the triangle inequality for $W_2$.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, Proposition 4 (Section 2.3), <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
