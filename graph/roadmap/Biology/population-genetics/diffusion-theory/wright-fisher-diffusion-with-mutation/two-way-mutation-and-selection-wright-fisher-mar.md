# Martingale problem for the Wright-Fisher diffusion with selection and two-way mutation

Let $\alpha, \theta_1, \theta_2 \in \mathbb R$. Use the
[selection-mutation generator](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)

$$L_{\alpha,\theta}f(x)=\tfrac12x(1-x)f''(x)
 +\left(\alpha x(1-x)+\tfrac12[\theta_1(1-x)-\theta_2x]\right)f'(x).$$

On a measurable space $\Omega$ with a filtration $(\mathcal F_t)_{t\ge0}$ and a measure $\mu$,
a process $X:[0,\infty)\times\Omega\to\mathbb R$ solves this martingale problem
if for every sample point its path lies in $[0,1]$ and is continuous, if $X_t$ is $\mathcal F_t$-measurable for every $t\ge 0$, and if for every
$f:\mathbb R\to\mathbb R$ of class $C^2$ the process

$$f(X_t)-f(X_0)-\int_0^t L_{\alpha,\theta}f(X_s)\,ds$$

is an $(\mathcal F_t)$-martingale under $\mu$. This is a definition, not an assertion that a solution exists or is unique.

In the diploid Wright–Fisher interpretation with $N$ individuals, time is in units of $2N$ generations, $s$ is the genic selection coefficient and $u_1,u_2$ are the per-generation mutation rates towards and away from the counted allele. This gives $\alpha=2Ns$, $\theta_1=4Nu_1$ and $\theta_2=4Nu_2$. The generator above defines the martingale problem for arbitrary real parameters, independently of this interpretation.

## Sources

- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 7.5, equations (7.20) and (7.24), for the two one-way generator conventions. The two-way martingale-problem formulation is stated directly using the linked generator.
