# Local modification adds no pure global phase

This page is about whether changing the reproduction rates of an irreducible quasi-transitive branching random walk with ageing at finitely many sites can produce a pure global survival phase when the original process has none.

**Setting.** On a countable set $X$, an ageing BRW $(X,\mathcal{R})$ with rates $\mathcal R=(r_{xy})_{x,y\in X}$ is the process in which each individual lives an Exp(1) lifetime and an individual born at $x$ at time $\bar t$ places children at $y$ at the arrival times of a Poisson process of intensity $\lambda r_{xy}(t-\bar t)$, with $\lambda>0$ and $r_{xy}\in L^1_{\mathrm{loc}}([0,\infty))$ non-negative. Let $k_{xy}=\int_0^\infty r_{xy}(s)\,e^{-s}\,ds$, $K=(k_{xy})_{x,y\in X}$, and let $k^{(n)}_{xy}$ be the entries of $K^n$. The process is *irreducible* if for all $x,y\in X$ there is $n$ with $k^{(n)}_{xy}>0$.

*Global survival* means the population never dies out with positive probability; *local survival* at $x$ means $x$ is visited at arbitrarily large times with positive probability. For an irreducible process, $\lambda_w$ is the infimum of the $\lambda>0$ for which there is global survival, and $\lambda_s$ is the infimum of the $\lambda>0$ for which there is local survival; neither depends on the starting site. The process has a *pure global survival phase* if $\lambda_w<\lambda_s$, and has no such phase if $\lambda_w=\lambda_s$.

An ageing BRW $(X,\mathcal{R})$ is a *local modification* of $(X,\mathcal{R}^*)$, with rates $\mathcal R^*=(r^*_{xy})$, if the set $\{x\in X:\ r_{xy}\ne r^*_{xy}\text{ for some }y\}$ is finite. An ageing BRW is *quasi-transitive* if there is a finite set $X_0\subseteq X$ such that for every $x\in X$ there is a bijection $\gamma:X\to X$ with $\gamma(x)\in X_0$ under which the reproduction laws are invariant, that is $r_{\gamma(u)\gamma(v)}=r_{uv}$ for all $u,v\in X$.

**Theorem.** An irreducible ageing BRW with a pure global survival phase ($\lambda_w<\lambda_s$) cannot be a local modification of an irreducible quasi-transitive one without such a phase.

## Sources

- D. Bertacchi, E. Montanaro, F. Zucca, "Branching random walks with ageing", *Mathematics* 14(6) (2026), 1088, Corollary 4.8, <https://doi.org/10.3390/math14061088> (preprint arXiv:2602.22783).
