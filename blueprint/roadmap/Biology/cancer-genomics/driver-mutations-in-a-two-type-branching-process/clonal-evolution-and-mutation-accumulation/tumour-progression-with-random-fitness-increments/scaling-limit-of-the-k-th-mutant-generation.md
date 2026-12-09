# Scaling limit of the k-th mutant generation

Mutations accumulate in a growing tumour, and each one raises the birth rate of the new lineage by a bounded random amount. This page asks how the number of $k$-th generation mutant cells, suitably rescaled, behaves in distribution at large times.

**Model.** A tumour starts from a type-0 population growing deterministically as $Z_0(t)=V_0e^{\lambda_0t}$, where $V_0$ is its size at time $0$ and $\lambda_0=a_0-d_0>0$ is the net growth rate of type-0 cells (birth rate $a_0$, death rate $d_0$). Type-$(k-1)$ cells give rise to type-$k$ mutants at rate $u_k$ per cell. Every mutation adds an independent random amount $X\sim\nu$ to the birth rate of the new lineage (death rate stays $d_0$), and each mutant founds a linear birth–death branching process. $Z_k(t)$ is the number of type-$k$ cells at time $t$. Assume $\nu$ has a density $g$ supported on $[0,b]$ with

$$(\ast)\qquad g \text{ continuous at } b,\quad g(b)>0,\quad g\le G \text{ on } [0,b],$$

for some constant $G$.

**Constants.** For $k\ge1$ define $p_k$ and $u_{1,k}$ by

$$k+p_k=\sum_{j=0}^{k-1}\frac{\lambda_0+kb}{\lambda_0+jb},\qquad u_{1,k}=\prod_{j=1}^{k}u_j^{\lambda_0/(\lambda_0+(j-1)b)}.$$

With $\lambda_j=\lambda_0+jb$, $a_j=a_0+jb$, $\Gamma$ the gamma function and

$$c_{h,j}=\frac{1}{\lambda_{j-1}}\Big(\frac{a_j}{\lambda_j}\Big)^{-1+\lambda_{j-1}/\lambda_j}\Gamma\!\Big(1+\frac{\lambda_{j-1}}{\lambda_j}\Big)\Gamma\!\Big(1-\frac{\lambda_{j-1}}{\lambda_j}\Big),$$

the constant $c_k(\lambda_0,b)$ is defined by the recursion $c_k(\lambda_0,b)=g(b)\,\frac{\lambda_k}{\lambda_0}\,c_{h,1}\,c_{k-1}(\lambda_1,b)^{\lambda_0/\lambda_1}$ of the source's proof of Theorem 5, where $c_{k-1}(\lambda_1,b)$ is the same constant for type-1 founders, with $\lambda_0,a_0$ replaced by $\lambda_1,a_1$. Unrolled, it reads

$$c_k(\lambda_0,b)=\prod_{j=1}^{k}\Big(g(b)\,\frac{\lambda_k}{\lambda_{j-1}}\,c_{h,j}\Big)^{\lambda_0/\lambda_{j-1}}.$$

(The closed product printed after the proof has $\lambda_{k-j+1}/\lambda_0$ in place of $\lambda_k/\lambda_{j-1}$; the two agree for $k=1$, but only the form above satisfies the recursion for $k\ge2$.) Below, $\Rightarrow$ denotes convergence in distribution as $t\to\infty$, and $V_k$ is the limit.

**Theorem.** Under $(\ast)$, for $k\ge1$ and $\theta\ge0$,

$$\mathbb E\exp\!\big(-\theta\,t^{k+p_k}e^{-(\lambda_0+kb)t}Z_k(t)\big)\to\exp\!\big(-c_k(\lambda_0,b)\,V_0u_{1,k}\,\theta^{\lambda_0/(\lambda_0+kb)}\big),$$

so $t^{k+p_k}e^{-(\lambda_0+kb)t}Z_k(t)\Rightarrow V_k$.

## Depends on

None.

## Proof depends on

- [Stable limit law of the first mutant generation](stable-limit-law-of-the-first-mutant-generation.md)

## Expansion

For later generations one treats type-1 lineages as a three-dimensional Poisson process of (time, increment, limiting size) and inducts, each generation adding a delay $(\log t)/(\lambda_0+jb)$; this gives the exponent $k+p_k$.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theoretical Population Biology 78 (2010); arXiv:1003.1927. <https://doi.org/10.48550/arXiv.1003.1927> — Theorem 5.
