# Gao–Hethcote disease transmission with density-dependent demographics

For SIRS models with logistic demographics, disease-induced death and standard incidence, the disease-free state at carrying capacity is stable when the invasion number $R_0=\lambda/(\gamma+\epsilon+b-rp)$ is below one and unstable when it exceeds one, and disease mortality forces every endemic equilibrium below carrying capacity.

Let $N=S+I+R$ with per-capita birth rate $b-rpN/K$ and death rate $d+r(1-p)N/K$, where $b>d>0$, $r=b-d$, $K>0$ and $p\in[0,1]$, so that births are nonnegative for $0\le N\le K$. Let the disease have standard incidence $\lambda SI/N$ with $\lambda>0$, recovery rate $\gamma>0$, loss of immunity rate $\delta\ge 0$ and disease-induced death rate $\epsilon\ge 0$, newborns being susceptible, so that $\dot N=r(1-N/K)N-\epsilon I$. At $N=K$ the per-capita death rate is $d+r(1-p)=b-rp>0$.

**Theorem (Gao and Hethcote, 1992).** Under the hypotheses above, the region $\{0<N\le K\}$ is positively invariant, the disease-free equilibrium $(S,I,R)=(K,0,0)$ is locally asymptotically stable if $R_0<1$ and unstable if $R_0>1$, where

$$
R_0=\frac{\lambda}{\gamma+\epsilon+b-rp},
$$

if $\epsilon=0$ then $N(t)\to K$ for every solution with $N(0)>0$, and if $\epsilon>0$ then every endemic equilibrium $(S^*,I^*,R^*)$ with $I^*>0$ has $N^*=S^*+I^*+R^*<K$, because $0=r(1-N^*/K)N^*-\epsilon I^*$. The source further classifies the global behaviour, including parameter regions in which disease mortality drives the population to low levels.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIRS model with logistic demographics, invariance of $\{0<N\le K\}$ and the disease-free equilibrium at carrying capacity.
2. Linearization at $(K,0,0)$ and the invasion number $R_0$.
3. Population equation at endemic equilibria and the logistic limit without disease mortality.

## Sources

- [L. Q. Gao and H. W. Hethcote, *Disease transmission models with density-dependent demographics*, Journal of Mathematical Biology 30 (1992), 717-731](https://doi.org/10.1007/BF00173265)
