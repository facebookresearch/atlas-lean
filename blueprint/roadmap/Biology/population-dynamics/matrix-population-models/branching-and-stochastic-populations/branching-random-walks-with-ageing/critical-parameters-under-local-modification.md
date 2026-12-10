# Critical parameters under local modification

This page is about how the global and local critical parameters of an irreducible branching random walk with ageing compare with those of a second process whose reproduction rates differ at finitely many sites, when the first process has a pure global survival phase.

**Setting.** On a countable set $X$, an ageing BRW $(X,\mathcal{R})$ with rates $\mathcal R=(r_{xy})_{x,y\in X}$ is the process in which each individual lives an Exp(1) lifetime and an individual born at $x$ at time $\bar t$ places children at $y$ at the arrival times of a Poisson process of intensity $\lambda r_{xy}(t-\bar t)$, with $\lambda>0$ and $r_{xy}\in L^1_{\mathrm{loc}}([0,\infty))$ non-negative. Let $k_{xy}=\int_0^\infty r_{xy}(s)\,e^{-s}\,ds$, $K=(k_{xy})_{x,y\in X}$, and let $k^{(n)}_{xy}$ be the entries of $K^n$.

*Global survival* means the population never dies out with positive probability; *local survival* at $x$ means $x$ is visited at arbitrarily large times with positive probability. The ageing BRWs here are *irreducible*: for all $x,y\in X$ there is $n$ with $k^{(n)}_{xy}>0$, so the critical parameters do not depend on the starting site. $\lambda_w$ is the infimum of the $\lambda>0$ for which there is global survival, and $\lambda_s$ is the infimum of the $\lambda>0$ for which there is local survival.

An ageing BRW $(X,\mathcal{R})$ with rates $\mathcal R=(r_{xy})$ is a *local modification* of $(X,\mathcal{R}^*)$, with rates $\mathcal R^*=(r^*_{xy})$, if the set $\{x\in X:\ r_{xy}\ne r^*_{xy}\text{ for some }y\}$ is finite. $\lambda_w^*$ and $\lambda_s^*$ are the global and local critical parameters of $(X,\mathcal{R}^*)$.

**Theorem.** If $\lambda_w<\lambda_s$ and $(X,\mathcal{R})$ is a local modification of $(X,\mathcal{R}^*)$, then (1) $\lambda_w^*\le\lambda_w$; (2) if $\lambda_w^*<\lambda_s^*$, then $\lambda_w^*=\lambda_w$; (3) if $\lambda_s^*\le\lambda_w$, then $\lambda_w^*=\lambda_s^*\le\lambda_w$, and if $\lambda_s^*>\lambda_w$, then $\lambda_w^*=\lambda_w<\lambda_s^*$.

## Sources

- D. Bertacchi, E. Montanaro, F. Zucca, "Branching random walks with ageing", *Mathematics* 14(6) (2026), 1088, Theorem 4.2, <https://doi.org/10.3390/math14061088> (preprint arXiv:2602.22783).
