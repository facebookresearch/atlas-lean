# Normalized substrate supply in the multispecies chemostat

**Lemma (Rapaport and Veruete, §3.3, proof of Lemma 2).** Let $N\ge 1$ be the number of species, $D>0$ the common removal rate, and $S_{in}>0$ the feed substrate concentration. For each $i$, let $\mu_i$ be a strictly increasing $C^1$ growth function on $[0,\infty)$ with $\mu_i(0)=0$. Let $\lambda_i$ be the solution of $\mu_i(\lambda_i)=D$ if one exists, and $\infty$ otherwise. Assume $\lambda_1<\cdots<\lambda_N$ and $\lambda_1<S_{in}$.

Let $s(t)$ denote the substrate concentration and $x_i(t)$ the biomass of species $i$ in a nonnegative solution on $[0,\infty)$ of

$$
\dot s=D(S_{in}-s)-\sum_{i=1}^N\mu_i(s)x_i,\qquad
\dot x_i=(\mu_i(s)-D)x_i\quad(1\le i\le N).
$$

If $x_1(0)>0$, then, with $b(t)=\sum_{i=1}^N x_i(t)$,

$$
\lim_{t\to\infty}\frac{S_{in}-s(t)}{b(t)}=1.
$$

## Depends on

- [Single-species chemostat break-even concentration](../single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Persistence of total biomass in the multispecies chemostat](multispecies-chemostat-total-biomass-persistence.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, §2, equation (1), Definition 1 and Assumptions 1–2; §3.2, Lemma 1(1) and (3); §3.3, proof of Lemma 2 (preprint pp. 3–6). <https://doi.org/10.3934/dcdsb.2018314>
