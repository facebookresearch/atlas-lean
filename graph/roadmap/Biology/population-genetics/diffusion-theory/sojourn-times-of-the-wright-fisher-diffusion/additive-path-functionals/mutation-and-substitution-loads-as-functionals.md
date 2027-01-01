# Mutation and substitution loads as path functionals

Consider a biallelic locus whose allele frequency $X$ follows a regular diffusion on $[0, 1]$ with accessible endpoints, absorption time $\tau$, fixation probability $u$ and Green's function $G$, so that $E_p\int_0^\tau g(X_t)\,dt = \int_0^1G(p, \xi)g(\xi)\,d\xi$ for continuous $g$ (Karlin and Taylor 1981, Chapter 15, Section 3; Ewens 2004, Chapter 4). A load is the integral of a fitness deficit along the path. For a deleterious mutant with genotype fitnesses $1$, $1 - hs$, $1 - s$ for zero, one and two copies under Hardy–Weinberg proportions, the reduction of mean fitness at frequency $x$ is $d(x) = 2hsx(1 - x) + sx^2$; for an advantageous allele with fitnesses $1$, $1 + hs$, $1 + s$ and $0 \le h \le 1$, so that the homozygote with fitness $1 + s$ is the fittest genotype, the deficit relative to the fittest genotype, the reference of the substitutional load (Haldane 1957; Kimura and Crow 1969, Section 3), is $d(x) = s - 2hsx(1 - x) - sx^2$.

The following definitions and identities are derived; the split of the substitutional load into the load of all origins and the load conditioned on fixation, with the latter computed from the fixation-conditioned diffusion, is that of Ewens (1972). The total deficit of one origin at $p = 1/M$, with $M$ gene copies, is $E_p\int_0^\tau d(X_t)\,dt = \int_0^1G(p, \xi)d(\xi)\,d\xi$. Since the conditional probability of eventual fixation given the path up to $t < \tau$ is $u(X_t)$, the part carried by origins that fix is

$$E_p\Bigl[\int_0^\tau d(X_t)\,dt;\ X_\tau = 1\Bigr] = \int_0^1G(p, \xi)\,d(\xi)\,u(\xi)\,d\xi,$$

and its quotient by $u(p)$, the integral of $d$ against the fixation-conditioned sojourn density, is the deficit per substitution; the difference between the total and the fixation-weighted part is the contribution of origins that are lost. If origins arise as a stationary stream at rate $\lambda$ per unit time, each starting at $1/M$ and evolving independently, the expected deficit accumulated per unit time is $\lambda$ times the total deficit of one origin, by linearity of expectation over the origins.

## Depends on

- [Standing regularity hypotheses for a diffusion on $(0, 1)$](../../selection-duality-and-general-one-dimensional-di/is-regular-diffusion.md)
- [Dirichlet Green's function of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Sojourn density conditioned on fixation](../../selection-duality-and-general-one-dimensional-di/conditional-green.md)

## Proof depends on

- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md), for the total deficit of one origin and its finiteness for bounded $d$
- [Moments of path functionals on the event of fixation](../../../../../Probability/stochastic-calculus/one-dimensional-diffusions/outcome-weighted-moment-recursion.md), the case $n = 1$, for the part carried by origins that fix
- [Mean contribution of a stationary stream of origins](../../../../../Probability/point-processes/palm-calculus-and-point-processes/mean-contribution-of-a-stationary-stream-of-origins.md), for the deficit per unit time of a stationary stream of origins

## Related results

- [Substitutional load at one locus with dominance](substitutional-load-with-dominance.md), the deficit $d$ for an advantageous allele
- [Expected total substitutional load and load for one gene substitution](substitutional-load-of-a-gene-substitution.md) and [Substitutional load per generation under a steady flux of advantageous mutations](substitutional-load-under-a-steady-flux-of-mutations.md), with the pages that follow from them, for the formulas of Kimura and Maruyama

## Expansion

The five steps that were named here have pages or are in the linked results: the deficit functions are explicit in the text, the total, the part of the origins that fix and the stationary stream are listed under Proof depends on, and the formulas from the literature are under Related results. A source check compares the split of the load with the article of Ewens (1972).

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), Chapter 15, Section 3.
- W. J. Ewens, *Mathematical Population Genetics I: Theoretical Introduction*, 2nd ed., Springer (2004), Chapter 4.
- J. B. S. Haldane, The cost of natural selection, J. Genet. 55 (1957), 511–524.
- M. Kimura and J. F. Crow, Natural selection and gene substitution, Genet. Res. 13 (1969), 127–141, Section 3. <https://doi.org/10.1017/S0016672300002846>
- M. Kimura and T. Maruyama, The substitutional load in a finite population, Heredity 24 (1969), 101–114.
- W. J. Ewens, Concepts of substitutional load in finite populations, Theor. Popul. Biol. 3 (1972), 153–161. <https://doi.org/10.1016/0040-5809(72)90024-X>
