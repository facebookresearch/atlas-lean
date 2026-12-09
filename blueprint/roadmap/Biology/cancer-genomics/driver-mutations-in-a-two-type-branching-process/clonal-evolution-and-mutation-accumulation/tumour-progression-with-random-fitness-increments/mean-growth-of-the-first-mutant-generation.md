# Mean growth of the first mutant generation

A tumour grows from type-0 cells, and each mutation raises the birth rate of the new lineage by a random amount drawn from a distribution with bounded support. This page asks how fast the expected number of first-generation (type-1) mutant cells grows in time.

**Model.** A tumour starts from a type-0 population growing deterministically as $Z_0(t)=V_0e^{\lambda_0t}$, where $V_0$ is its size at time $0$ and $\lambda_0=a_0-d_0>0$ is the net growth rate of type-0 cells (birth rate $a_0$, death rate $d_0$). Type-0 cells give rise to type-1 mutants at rate $u_1$ per cell. Every mutation adds an independent random amount $X\sim\nu$ to the birth rate of the new lineage (death rate stays $d_0$), and each mutant founds a linear birth–death branching process. $Z_1(t)$ is the number of type-1 cells at time $t$. Assume $\nu$ has a density $g$ supported on $[0,b]$ with

$$(\ast)\qquad g \text{ continuous at } b,\quad g(b)>0,\quad g\le G \text{ on } [0,b],$$

for some constant $G$. Here $f(t)\sim h(t)$ means $f(t)/h(t)\to1$ as $t\to\infty$.

**Theorem.** Under $(\ast)$, $\displaystyle \mathbb E Z_1(t)\sim\frac{V_0u_1\,g(b)}{b\,t}\,e^{(\lambda_0+b)t}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The dominant contribution comes from increments $x=b-O(1/t)$: the density near $b$ produces the $1/t$ in the mean.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theoretical Population Biology 78 (2010); arXiv:1003.1927. <https://doi.org/10.48550/arXiv.1003.1927> — Theorem 1.
