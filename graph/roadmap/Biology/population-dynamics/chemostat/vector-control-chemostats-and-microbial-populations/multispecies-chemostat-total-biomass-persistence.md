# Persistence of total biomass in the multispecies chemostat

**Lemma (Rapaport and Veruete, §3.2, Lemma 1(3)).** Let $N\ge 1$ be the number of species, $D>0$ the common removal rate, and $S_{in}>0$ the feed substrate concentration. For each $1\le i\le N$, let $\mu_i$ be a strictly increasing $C^1$ growth function on $[0,\infty)$ with $\mu_i(0)=0$. Define the break-even concentration $\lambda_i$ by $\mu_i(\lambda_i)=D$ when a solution exists and by $\lambda_i=\infty$ otherwise. Assume $\lambda_1<\cdots<\lambda_N$ and $\lambda_1<S_{in}$.

Let $s(t)$ be the substrate concentration and $x_i(t)$ the biomass of species $i$ in a nonnegative solution on $[0,\infty)$ of

$$
\dot s=D(S_{in}-s)-\sum_{i=1}^N\mu_i(s)x_i,\qquad
\dot x_i=(\mu_i(s)-D)x_i\quad(1\le i\le N).
$$

If some species $k\in\{1,\ldots,N\}$ has $x_k(0)>0$ and $\lambda_k<S_{in}$, there exists a constant $c>0$ such that $\sum_{i=1}^N x_i(t)\ge c$ for every $t>0$.

## Depends on

- [Single-species chemostat break-even concentration](../single-species-chemostat-break-even-concentration.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, §2, equation (1), Definition 1 and Assumptions 1–2; §3.2, Lemma 1(3) (preprint pp. 3–6). <https://doi.org/10.3934/dcdsb.2018314>
