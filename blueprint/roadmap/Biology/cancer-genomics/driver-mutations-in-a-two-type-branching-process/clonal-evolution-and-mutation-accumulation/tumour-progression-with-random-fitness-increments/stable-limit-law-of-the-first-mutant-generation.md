# Stable limit law of the first mutant generation

In a tumour where each mutation raises the birth rate of the new lineage by a bounded random amount, this page asks how the number of first-generation mutant cells, suitably rescaled, behaves in distribution at large times, beyond its mean.

**Model.** A tumour starts from a type-0 population growing deterministically as $Z_0(t)=V_0e^{\lambda_0t}$, where $V_0$ is its size at time $0$ and $\lambda_0=a_0-d_0>0$ is the net growth rate of type-0 cells (birth rate $a_0$, death rate $d_0$). Type-0 cells give rise to type-1 mutants at rate $u_1$ per cell. Every mutation adds an independent random amount $X\sim\nu$ to the birth rate of the new lineage (death rate stays $d_0$), and each mutant founds a linear birth–death branching process. $Z_1(t)$ is the number of type-1 cells at time $t$. Assume $\nu$ has a density $g$ supported on $[0,b]$ with

$$(\ast)\qquad g \text{ continuous at } b,\quad g(b)>0,\quad g\le G \text{ on } [0,b],$$

for some constant $G$. Below, $\Gamma$ is the gamma function, $\Rightarrow$ denotes convergence in distribution as $t\to\infty$, and $\Pr(V_1>v)\asymp v^{-\alpha}$ means that $\Pr(V_1>v)$ lies between two positive constant multiples of $v^{-\alpha}$ for all large $v$.

**Theorem.** Under $(\ast)$, with $p=b/\lambda_0$, for $\theta\ge0$,

$$\mathbb E\exp\!\big(-\theta\,t^{1+p}e^{-(\lambda_0+b)t}Z_1(t)\big)\to\exp\!\big(-V_0u_1\,\theta^{\lambda_0/(\lambda_0+b)}\,c_1(\lambda_0,b)\big),$$

with

$$c_1(\lambda_0,b)=\frac{g(b)}{\lambda_0}\Big(\frac{a_0+b}{\lambda_0+b}\Big)^{-b/(\lambda_0+b)}\Gamma\!\Big(\frac{\lambda_0}{\lambda_0+b}\Big)\Gamma\!\Big(1-\frac{\lambda_0}{\lambda_0+b}\Big),$$

so $t^{1+p}e^{-(\lambda_0+b)t}Z_1(t)\Rightarrow V_1$, a one-sided stable law of index $\lambda_0/(\lambda_0+b)$ with $\Pr(V_1>v)\asymp v^{-\lambda_0/(\lambda_0+b)}$.

## Depends on

- [Stable distribution of a given index](../../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/is-stable.md)

## Proof depends on

None.

## Expansion

Mutations to type 1 form a Poisson process on $[0,t]\times[0,b]$ with intensity $u_1V_0e^{\lambda_0s}\,ds\,g(x)dx$ (Section 2 of the source omits the factor $u_1$, which its formulas carry), a point $(s,x)$ meaning a mutant born at time $s$ with birth rate $a_0+x$. Conditioning on this process gives the exact Laplace transform

$$\mathbb Ee^{-\theta Z_1(t)}=\exp\Big(-u_1\int_0^b g(x)\int_0^tV_0e^{\lambda_0s}\big(1-\tilde\phi_{x,t-s}(\theta)\big)\,ds\,dx\Big),$$

where $\tilde\phi_{x,r}$ is the Laplace transform of a birth–death process with rates $a_0+x,d_0$ started from one cell. The dominant contribution comes from increments $x=b-O(1/t)$ born near time $(\log t)/\lambda_0$: the density near $b$ produces the $1/t$ in the mean, and the timing produces the extra $t^{-p}$ in the typical size.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theoretical Population Biology 78 (2010); arXiv:1003.1927. <https://doi.org/10.48550/arXiv.1003.1927> — Theorem 2.
