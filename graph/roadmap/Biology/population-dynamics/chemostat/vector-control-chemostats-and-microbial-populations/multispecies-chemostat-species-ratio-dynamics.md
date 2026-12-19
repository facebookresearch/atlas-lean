# Species-ratio dynamics in the multispecies chemostat

**Lemma (Rapaport and Veruete, §3.4, equation (12)).** Let $N\ge 2$ be the number of species, $D>0$ their common removal rate, and $S_{in}>0$ the feed substrate concentration. For each $1\le i\le N$, let $\mu_i:[0,\infty)\to\mathbb{R}$ be a strictly increasing $C^1$ growth function with $\mu_i(0)=0$. Let the substrate concentration $s$ and the species biomasses $x_1,\ldots,x_N$ form a nonnegative $C^1$ solution on $[0,\infty)$ of the unit-yield chemostat equations:

$$
\dot s=D(S_{in}-s)-\sum_{i=1}^N\mu_i(s)x_i,\qquad
\dot x_i=(\mu_i(s)-D)x_i\quad(1\le i\le N).
$$

If $x_1(0)>0$, then $x_1(t)>0$ for all $t\ge 0$, and each ratio $r_i(t)=x_i(t)/x_1(t)$ for $2\le i\le N$ obeys

$$
\dot r_i(t)=(\mu_i(s(t))-\mu_1(s(t)))r_i(t).
$$

## Depends on

- [The chemostat vector field](../vector-field.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, §2, equation (1) and Assumption 1; §3.4, opening of the proof of Proposition 2 and equation (12) (preprint pp. 3, 7). <https://doi.org/10.3934/dcdsb.2018314>
