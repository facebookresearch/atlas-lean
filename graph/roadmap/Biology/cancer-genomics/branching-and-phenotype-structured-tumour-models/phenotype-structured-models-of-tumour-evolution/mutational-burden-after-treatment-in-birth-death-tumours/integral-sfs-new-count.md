# Expected spectrum of new mutations (Eq. (7))

Let $N_0\ge1$ be the number of founders and let $m,b,d,t\ge0$, with $b+d>0$. Each daughter has a Poisson mutation count of mean $m$. All expectations, variances, and integrability in this statement are taken under the law given survival to $t$. Here $p(x\to y,s)$ is the birth–death transition formula and $N(s)=N_0e^{(b-d)s}$. For $k\ge1$, the count $S_k^{(\mathrm{new})}$ of new mutations carried by exactly $k$ cells at $t$ is integrable and

$$
E[S_k^{(\mathrm{new})}]=\frac{\int_0^t 2mb\,N(s)\,p(1\to k,t-s)\,ds}{1-p(N_0\to0,t)} .
$$

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (7).
