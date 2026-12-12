# Brookmeyer–Gail back-calculation of HIV infection curves

AIDS diagnoses are the convolution of HIV infection incidence with the incubation distribution; back-calculation fits a parametric infection curve by Poisson maximum likelihood, but information about infections shortly before the last observation is small because few of them have yet been diagnosed.

Let $g_\theta(s)\ge 0$, $s\ge 0$, be a parametric HIV infection rate with parameter $\theta$ in an open set of $\mathbb{R}^q$, $F$ a known incubation distribution function with $F(u)=0$ for $u\le 0$, and let diagnoses in intervals $(t_{j-1},t_j]$, $j=1,\dots,J$, be independent Poisson counts with means $\mu_j(\theta)=\int_0^{t_J}g_\theta(s)\bigl(F(t_j-s)-F(t_{j-1}-s)\bigr)ds>0$, differentiable in $\theta$.

**Theorem (Brookmeyer and Gail, 1988).** Under the hypotheses above, the expected cumulative number of diagnoses by time $t$ is $A(t)=\int_0^tg_\theta(s)F(t-s)\,ds$, and the Fisher information for $\theta$ is

$$
\mathcal{I}(\theta)=\sum_{j=1}^{J}\frac{\nabla_\theta\mu_j(\theta)\,\nabla_\theta\mu_j(\theta)^{T}}{\mu_j(\theta)} ,
$$

so $\theta$ is locally identifiable when this matrix is nonsingular. Infections at time $s$ enter the $j$-th mean with weight $F(t_j-s)-F(t_{j-1}-s)$, and these weights sum over $j$ to $F(t_J-s)$, which is small for $s$ near $t_J$ when the incubation distribution puts little mass on short delays, so recent infections are poorly determined. For the estimands, $\int_0^tg_\theta(s)\,ds\ge\int_0^tg_\theta(s)F(T-s)\,ds$ for every $T\ge t$, since $F\le 1$: the expected number infected by $t$ is at least the expected number of them diagnosed by $T$, which with a known incubation distribution gives the source's lower bounds on cumulative infections.

## Depends on

None.

## Proof depends on

- [L² weak law of large numbers](../../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Convolution model linking infection incidence, incubation and diagnoses.
2. Poisson likelihood, its score and Fisher information.
3. Weak information about recent infections, local identifiability and lower bounds on cumulative infections.

## Sources

- [R. Brookmeyer and M. H. Gail, *A Method for Obtaining Short-Term Projections and Lower Bounds on the Size of the AIDS Epidemic*, Journal of the American Statistical Association 83 (1988), 301-308](https://doi.org/10.1080/01621459.1988.10478599)
