# Poisson structure of the first-generation limit

In a tumour where each mutation raises the birth rate of the new lineage by a bounded random amount, the rescaled first mutant generation has a limit $V_1$. This page asks how that limit is built up from the contributions of separate mutant lineages.

**Model.** A tumour starts from a type-0 population growing deterministically as $Z_0(t)=V_0e^{\lambda_0t}$, where $V_0$ is its size at time $0$ and $\lambda_0=a_0-d_0>0$ is the net growth rate of type-0 cells (birth rate $a_0$, death rate $d_0$). Type-0 cells give rise to type-1 mutants at rate $u_1$ per cell. Every mutation adds an independent random amount $X\sim\nu$ to the birth rate of the new lineage (death rate stays $d_0$), and each mutant founds a linear birth–death branching process. $Z_1(t)$ is the number of type-1 cells at time $t$. Assume $\nu$ has a density $g$ supported on $[0,b]$ with

$$(\ast)\qquad g \text{ continuous at } b,\quad g(b)>0,\quad g\le G \text{ on } [0,b],$$

for some constant $G$. With $p=b/\lambda_0$, $V_1$ is the limit in distribution of $t^{1+p}e^{-(\lambda_0+b)t}Z_1(t)$ as $t\to\infty$. For a point process on $(0,\infty)$, $\mu(z,\infty)$ is the expected number of its points greater than $z$. The constant $A_1$, computed in the source's proof, is

$$A_1(\lambda_0,b)=\frac{g(b)}{\lambda_0}\Big(\frac{\lambda_0+b}{a_0+b}\Big)^{b/(\lambda_0+b)}\Gamma\!\Big(\frac{\lambda_0}{\lambda_0+b}\Big),$$

where $\Gamma$ is the gamma function.

**Theorem.** Under $(\ast)$, $V_1$ is the sum of the points of a Poisson process on $(0,\infty)$ with mean measure $\mu(z,\infty)=A_1(\lambda_0,b)\,u_1V_0\,z^{-\lambda_0/(\lambda_0+b)}$, with $A_1$ as above: many mutant lineages contribute to the first generation.

## Depends on

- [Stable limit law of the first mutant generation](stable-limit-law-of-the-first-mutant-generation.md)

## Proof depends on

None.

## Expansion

Mutations to type 1 form a Poisson process on $[0,t]\times[0,b]$ with intensity $u_1V_0e^{\lambda_0s}\,ds\,g(x)dx$, a point $(s,x)$ meaning a mutant born at time $s$ with birth rate $a_0+x$. Each surviving lineage grows like $\zeta e^{(\lambda_0+x)(t-s)}$ with $\zeta$ exponential, which turns the limit into a sum over a Poisson point process with power-law intensity.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theoretical Population Biology 78 (2010); arXiv:1003.1927. <https://doi.org/10.48550/arXiv.1003.1927> — Theorem 3.
