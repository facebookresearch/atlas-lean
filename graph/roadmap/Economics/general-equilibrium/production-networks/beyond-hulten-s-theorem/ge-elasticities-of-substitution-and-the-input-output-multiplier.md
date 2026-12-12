# GE elasticities of substitution and the input-output multiplier

Let $f : \mathbb{R}^N_{>0} \to \mathbb{R}_{>0}$ be differentiable with positive partial derivatives $f_i = \partial f/\partial A_i$, and with $A \mapsto \log(f_i/f_j)$ differentiable in $\log A_i$.

- The *pseudo elasticity of substitution* $\rho_{ij}$ of $f$ between $i$ and $j$ is defined by

    $$\frac{1}{\rho_{ij}} = -\frac{\partial \log(f_i/f_j)}{\partial \log A_i}.$$

    The defined quantity is $1/\rho_{ij}$, which may be $0$. When $f$ is homogeneous of degree one, this is the Morishima elasticity of substitution.

In an [efficient production economy](efficient-production-economy-with-hicks-neutral-productivity.md), apply these definitions to the equilibrium output function $f = Y$:

- $\rho_{ij}$ is the *GE elasticity of substitution* between $i$ and $j$;
- the *input-output multiplier* is

    $$\xi = \sum_{i=1}^N \frac{\partial \log Y}{\partial \log A_i},$$

    the percentage change in aggregate output from a uniform one-percent increase in every technology.

By [Hulten's theorem](hulten-s-theorem.md), $\xi = \sum_i \lambda_i$, the ratio of total sales to GDP.

## Depends on

- [Efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 2, equation (1), Definitions 1 and 2. Locators are to NBER Working Paper 23145, revised September 2018, pp. 8–9.
