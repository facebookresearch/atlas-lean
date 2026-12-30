# The advantage of a mutation-rate modifier in an asexual population builds up over time

**Model.** In an infinite asexual population with discrete generations, an individual with $k$ deleterious mutations has fitness $(1-s)^k$, where $0<s<1$, and each of its offspring acquires a Poisson distributed number of new deleterious mutations, independent of $k$. The mean of this number is $U>0$ for the residents, whose loads are at the [Poisson equilibrium](../../../population-genetics/mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md) with mean $U/s$.

At time $0$ a modifier appears in some individuals whose loads have the same distribution. Its carriers have offspring that acquire $U'\ge0$ new mutations in the mean, transmit the modifier to all offspring, and pay a direct cost: their fitness is multiplied by $1-c$, where $0\le c<1$. Let $x_t$ be the number of carriers divided by the number of residents in generation $t$.

**Theorem.** For every $t\ge0$,

$$
\frac{x_{t+1}}{x_t}=(1-c)\exp\Bigl((U-U')\bigl(1-(1-s)^t\bigr)\Bigr),
$$

and therefore, for every $T\ge0$,

$$
x_T=x_0\,(1-c)^T\exp\Bigl((U-U')\Bigl(T-\frac{1-(1-s)^T}{s}\Bigr)\Bigr).
$$

So a modifier has no indirect advantage in the first generation. Its relative fitness tends to $(1-c)e^{U-U'}$, which does not depend on $s$, and it increases in the long run if and only if $(1-c)e^{U-U'}>1$.

## Depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../../population-genetics/mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)

## Proof depends on

- [Finite sums of independent Poisson variables are Poisson](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md)

## Expansion

First find the passages of the cited articles that concern the selective advantage of a modifier through the deleterious mutations it avoids, and give their locators. The proof follows the load of the carriers, which stays Poisson distributed.

## Sources

- M. Lynch, Evolution of the mutation rate, *Trends Genet.* 26 (2010), 345–352, <https://doi.org/10.1016/j.tig.2010.05.003> (not read; unverified), for the question.
- M. Lynch, M. S. Ackerman, J.-F. Gout, H. Long, W. Sung, W. K. Thomas and P. L. Foster, Genetic drift, selection and the evolution of the mutation rate, *Nat. Rev. Genet.* 17 (2016), 704–714, <https://doi.org/10.1038/nrg.2016.104> (not read; unverified), for the question.
- The two formulas are derived here.
