# Mutation load and fixation-conditioned load as path functionals

Consider a biallelic locus whose allele frequency $X$ follows a regular diffusion on $[0, 1]$ with accessible endpoints, absorption time $\tau$, fixation probability $u$ and Green's function $G$, so that $E_p\int_0^\tau g(X_t)\,dt = \int_0^1 G(p, \xi)g(\xi)\,d\xi$ for continuous $g$. This node covers two loads written as integrals of a fitness deficit $d$ along the path. For a deleterious mutant with genotype fitnesses $1$, $1 - hs$, $1 - s$ for zero, one and two copies under Hardy–Weinberg proportions, the reduction of mean fitness at frequency $x$ is $d(x) = 2hsx(1 - x) + sx^2$, and the total deficit of one origin at $p = 1/M$, with $M$ gene copies, is $\int_0^1 G(p, \xi)d(\xi)\,d\xi$. For an advantageous allele with deficit $d = \ell$, the [substitutional load](substitutional-load-with-dominance.md), the part of the total carried by origins that fix is

$$E_p\Bigl[\int_0^\tau d(X_t)\,dt;\ X_\tau = 1\Bigr] = \int_0^1 G(p, \xi)\,d(\xi)\,u(\xi)\,d\xi,$$

because the conditional probability of eventual fixation given the path up to $t < \tau$ is $u(X_t)$; its quotient by $u(p)$ is the deficit per substitution under the [sojourn density conditioned on fixation](../../selection-duality-and-general-one-dimensional-di/conditional-green.md), and the difference between the total and this part is carried by origins that are lost. The split of the substitutional load into the load of all origins and the load conditioned on fixation is that of Ewens (1972); the [load for one gene substitution](substitutional-load-of-a-gene-substitution.md) of Kimura and Maruyama instead divides the total over all origins by $u(p)$.

## Expansion

1. The deficit function of a deleterious allele with dominance $h$, and its total over one origin as a Green potential, finite for bounded $d$.
2. The fixation-weighted deficit, the deficit per substitution under the sojourn density conditioned on fixation, and the lost-origin remainder, each as a page with its source.
3. The mutation load per unit time of a stationary stream of deleterious origins, after the [steady-flux substitutional load](substitutional-load-under-a-steady-flux-of-mutations.md).
4. Source-specific mutation-load formulas for finite populations, as separate statements.

## Depends on

- [Standing regularity hypotheses for a diffusion on $(0, 1)$](../../selection-duality-and-general-one-dimensional-di/is-regular-diffusion.md)
- [Dirichlet Green's function of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Sojourn density conditioned on fixation](../../selection-duality-and-general-one-dimensional-di/conditional-green.md)
- [Substitutional load at one locus with dominance](substitutional-load-with-dominance.md)
- [Expected total substitutional load and load for one gene substitution](substitutional-load-of-a-gene-substitution.md)

## Proof depends on

None.

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), Chapter 15, Section 3 (not read; unverified).
- W. J. Ewens, *Mathematical Population Genetics I: Theoretical Introduction*, 2nd ed., Springer (2004), Chapter 4 (not read; unverified).
- J. B. S. Haldane, The cost of natural selection, *J. Genet.* 55 (1957), 511–524 (not read; unverified).
- M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity* 24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>: §3, (3.10), p. 107.
- W. J. Ewens, Concepts of substitutional load in finite populations, *Theor. Popul. Biol.* 3 (1972), 153–161, <https://doi.org/10.1016/0040-5809(72)90024-X> (not read; unverified).
