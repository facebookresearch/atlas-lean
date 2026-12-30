# Two competitors in two switching environments

Two species with densities $x=(x_1,x_2)\in[0,\infty)^2$ live in an environment $k\in\{1,2\}$. In environment $k$ species $i$ has per-capita drift

$$f_i(x,k)=\ell_i(k)-a_{i1}(k)x_1-a_{i2}(k)x_2,$$

where $\ell_i(k)$ is real, every competition coefficient $a_{ij}(k)$ is positive and all diffusion coefficients vanish. The environment switches from $1$ to $2$ at constant rate $r>0$ and from $2$ to $1$ at constant rate $s>0$. Let the transition laws $K_t$ of the joint process realize this piecewise deterministic model, in the martingale-problem sense of [Invasion-rate criterion for stochastic coexistence](invasion-rate-criterion-for-stochastic-coexistence.md). Assume that each species' intrinsic growth averaged under the environmental weights $\big(\tfrac{s}{r+s},\tfrac{r}{r+s}\big)$ is positive:

$$\frac{s}{r+s}\,\ell_i(1)+\frac{r}{r+s}\,\ell_i(2)>0,\qquad i=1,2.$$

For each species $i$ let $\mu_i$ be a probability invariant under every $K_t$ and carried by the states with $x_i>0$ and $x_j=0$ for $j\ne i$. With $\lambda_i(\mu)=\int f_i\,d\mu$ (taken to be $0$ when $f_i$ is not $\mu$-integrable), suppose $\lambda_1(\mu_2)>0$ and $\lambda_2(\mu_1)>0$. Then:

1. for every $\varepsilon>0$ there is $\delta>0$ such that $\liminf_{t\to\infty}K_t\big((x,k),\{x_1\ge\delta,\ x_2\ge\delta\}\big)\ge1-\varepsilon$ for every state with $x_1>0$ and $x_2>0$;
2. there is exactly one invariant probability $\pi$ carried by the states with both densities positive, and from every such state $z$, $\int\varphi\,dK_t(z,\cdot)\to\int\varphi\,d\pi$ for every bounded continuous real-valued function $\varphi$ on the states.

## Remarks

The source's claims beyond the statement above. Hening and Li report that switching can allow coexistence even when each environment in isolation favours just one species (§6.3, paragraph after Theorem 6.1). They present a numerical illustration in §6.4, item 3 and Figure 3. The cited preprint does not settle this claim.

## Sources

- Alexandru Hening and Yao Li, *Stationary distributions of persistent ecological systems*, arXiv:2003.04398v2 (2021), <https://arxiv.org/abs/2003.04398v2>: invasion rates (3.3), dynamics (6.4) and coexistence in Theorem 6.1. This statement takes the axis laws as given, uses zero for a nonintegrable rate and takes convergence to mean weak convergence.
