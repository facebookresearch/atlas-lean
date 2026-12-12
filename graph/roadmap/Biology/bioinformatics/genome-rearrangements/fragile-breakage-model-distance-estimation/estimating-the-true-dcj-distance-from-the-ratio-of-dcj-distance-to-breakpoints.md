# Estimating the true DCJ distance from the ratio of DCJ distance to breakpoints

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges, and $c_\ell$ counts them. Only non-trivial cycles ($\ell\ge 2$) are observable from the synteny blocks of $P,Q$: the observable quantities are $c_\ell$ for $\ell\ge2$, the number of broken fragile regions $b=\sum_{\ell\ge2}\ell c_\ell$ and the DCJ distance $d=b-\sum_{\ell\ge2}c_\ell$, while $n$, $c_1$ and the true distance $k$ are hidden.

Let $p_\ell=e^{-\gamma\ell}(\gamma\ell)^{\ell-1}/\ell!$ be the asymptotic fraction of edges in $\ell$-cycles from [Borel law for breakpoint-graph cycles under random DCJs](borel-law-for-breakpoint-graph-cycles-under-random-dcjs.md), with $k=\lfloor\gamma n/2\rfloor$.

**Corollary 1.** $\dfrac bn=1-e^{-\gamma}+o_p(1)$.

**Corollary 2.** $\dfrac dn=1-\sum_{\ell\ge1}\dfrac{p_\ell}{\ell}+o_p(1)$.

**Estimator.** Consequently

$$\frac db\approx\frac{1-\sum_{\ell\ge1}\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell\cdot\ell!}}{1-e^{-\gamma}},$$

an increasing function of $\gamma$ taking each value in $[1/2,1)$ once. Solving it for $\gamma$ (e.g. by bisection) from the observed $d/b$ gives $\hat n=b/(1-e^{-\hat\gamma})$ and $\hat k=\hat\gamma\hat n/2$. An alternative uses short cycles only: $b/\sum_{\ell=2}^{m}\ell c_\ell$ estimates $f_m(\gamma)=(1-e^{-\gamma})/\sum_{\ell=2}^{m}p_\ell$, which is also increasing in $\gamma$.

## Remarks

The source's claims beyond the statement above.

- "In particular, $\gamma=1$ corresponds to $\frac{d}{b} \approx 0.79$. That is, if $\frac{d}{b}<0.79$, then the process is in the parsimony phase and the true distance $k$ is accurately approximated by the DCJ distance $d$." (Alexeev and Alekseyev 2017, section "Estimation algorithm", on the ratio $d/b$.)
- "Our simulations demonstrate that this estimation method is robust for $\gamma<2$. For larger values of $\gamma$, the estimator is too sensitive to small random deviations." (Alexeev and Alekseyev 2017, section "Estimation algorithm", on the ratio $d/b$.)
- "In our simulations with $n=1000$ (see *Discussion*), the estimator is very precise for values $\gamma<2.5$ with the relative error below 10% in 95% of observations." (Alexeev and Alekseyev 2017, section "Estimation algorithm", on the short-cycle estimator $f_m$.)

## Depends on

- [Borel law for breakpoint-graph cycles under random DCJs](borel-law-for-breakpoint-graph-cycles-under-random-dcjs.md)
- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Corollary 1, Corollary 2, equations (3) and (4) and the estimation algorithm, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
