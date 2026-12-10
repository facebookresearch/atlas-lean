# Binning circle phases into p stages

Experiments on periodic processes often record each individual only by the stage it is in, one of $p$ equally long arcs of the cycle, rather than by its exact phase. This page asks how much the synchrony seen through these stages can differ from the synchrony of the true phases.

Let $S^1=[0,1)$ be the circle of circumference one with the arc-length metric $d(x,y)=\min(|x-y|,1-|x-y|)$, and for an integer $p\ge1$ let $S^1_p=\{0,\dots,p-1\}$ with $d_p(x,y)=\min(|x-y|/p,1-|x-y|/p)$; state $i$ stands for the point $x_i=i/p$, and $d_p(i,j)=d(x_i,x_j)$. For a compact metric space $(Y,\rho)$ and a Borel probability measure $\pi$ on $Y$, the generalized (Frechet) variance and the synchrony are $\operatorname{Var}_{(Y,\rho)}(\pi)=\inf_{\alpha\in Y}\int_Y\rho(x,\alpha)^2\,d\pi(x)$ and $F_{(Y,\rho)}(\pi)=1-\operatorname{Var}_{(Y,\rho)}(\pi)^{1/2}/\nu_{(Y,\rho)}$, where $\nu_{(Y,\rho)}=\sup_{\pi'}\operatorname{Var}_{(Y,\rho)}(\pi')^{1/2}$ over Borel probability measures $\pi'$ on $Y$. Binning sends each phase to its stage: $g:S^1\to S^1_p$ maps the half-open arc of length $1/p$ centred at $x_i$ to $i$, so that $d(x,x_{g(x)})\le1/(2p)$, and a population with phase distribution $\pi\in\mathcal P(S^1)$ is observed as $g_*\pi$, $g_*\pi(E)=\pi(g^{-1}(E))$.

**Proposition.** For every $\pi\in\mathcal P(S^1)$, binning phases into $p$ stages changes synchrony by less than $3\sqrt3/p$: $|F_{(S^1,d)}(\pi)-F_{(S^1_p,d_p)}(g_*\pi)|<3\sqrt3/p$.

## Sources

- Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase, "Generalized Measures of Population Synchrony", *Mathematical Biosciences* 380 (2025), 109344, example "Discrete Circles (Uniform)", consequence of Proposition 4, <https://doi.org/10.1016/j.mbs.2024.109344> (preprint arXiv:2406.15987).
