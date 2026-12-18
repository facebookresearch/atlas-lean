# Multi-allelic Wright–Fisher generator with diploid selection

Let $K\ge 2$ be an integer and let $\Delta=\{x\in\mathbb R^{K-1}:x_i\ge 0,\ \sum_{i=1}^{K-1}x_i\le 1\}$, with $x_K=1-\sum_{i=1}^{K-1}x_i$. Take population-scaled parent-independent mutation parameters $\theta_i>0$ for $1\le i\le K$ and a real symmetric $K\times K$ matrix $\sigma$ of population-scaled diploid selection coefficients with $\sigma_{KK}=0$. Write $\theta_*=\sum_{i=1}^K\theta_i$, $\sigma_i(x)=\sum_{j=1}^K\sigma_{ij}x_j$, and $F(x)=\sum_{i=1}^K x_i\sigma_i(x)$. For a real function $f$ twice continuously differentiable on a neighborhood of $\Delta$, the backward generator has the differential expression

$$
\mathcal L f(x)=\frac12\sum_{i,j=1}^{K-1}x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)+\sum_{i=1}^{K-1}\left[\frac{\theta_i-\theta_*x_i}{2}+x_i\bigl(\sigma_i(x)-F(x)\bigr)\right]\partial_i f(x).
$$

Here $\partial_i$ differentiates in the $i$-th simplex coordinate and $\delta_{ij}$ is $1$ for $i=j$ and $0$ otherwise. Write $\mathcal L_0$ for the same expression with $\sigma=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.1, equations (1)–(3) and the drift formulas.
