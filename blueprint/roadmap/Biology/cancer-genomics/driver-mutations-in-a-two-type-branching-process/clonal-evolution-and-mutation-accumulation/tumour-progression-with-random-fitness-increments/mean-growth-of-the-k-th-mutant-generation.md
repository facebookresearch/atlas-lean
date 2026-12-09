# Mean growth of the k-th mutant generation

Mutations accumulate in a growing tumour, and each one raises the birth rate of the new lineage by a bounded random amount. This page asks how fast the expected number of $k$-th generation (type-$k$) mutant cells grows in time, for any $k\ge1$.

**Model.** A tumour starts from a type-0 population growing deterministically as $Z_0(t)=V_0e^{\lambda_0t}$, where $V_0$ is its size at time $0$ and $\lambda_0=a_0-d_0>0$ is the net growth rate of type-0 cells (birth rate $a_0$, death rate $d_0$). Type-$(k-1)$ cells give rise to type-$k$ mutants at rate $u_k$ per cell. Every mutation adds an independent random amount $X\sim\nu$ to the birth rate of the new lineage (death rate stays $d_0$), and each mutant founds a linear birth–death branching process. $Z_k(t)$ is the number of type-$k$ cells at time $t$. Assume $\nu$ has a density $g$ supported on $[0,b]$ with

$$(\ast)\qquad g \text{ continuous at } b,\quad g(b)>0,\quad g\le G \text{ on } [0,b],$$

for some constant $G$. Here $f(t)\sim h(t)$ means $f(t)/h(t)\to1$ as $t\to\infty$.

**Theorem.** Under $(\ast)$, for every $k\ge1$,

$$\mathbb EZ_k(t)\sim\frac{V_0\,u_1\cdots u_k\,g(b)^k}{t^k\,b^k\,k!}\,e^{(\lambda_0+kb)t}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theoretical Population Biology 78 (2010); arXiv:1003.1927. <https://doi.org/10.48550/arXiv.1003.1927> — Theorem 4.
