# Biomass-proportion dynamics in the multispecies chemostat

**Lemma (Rapaport and Veruete, §3.1, equations (3)–(4)).** Let $N\ge 1$ be the number of species, $D>0$ the common removal rate, and $S_{in}>0$ the feed substrate concentration. For each species $i$, let $\mu_i$ be a strictly increasing $C^1$ growth function on $[0,\infty)$ with $\mu_i(0)=0$. Let $s$ be the substrate concentration and $x_i$ the biomass of species $i$ in a nonnegative solution of the unit-yield chemostat equations:

$$
\dot s=D(S_{in}-s)-\sum_{i=1}^N\mu_i(s)x_i,\qquad
\dot x_i=(\mu_i(s)-D)x_i\quad(1\le i\le N).
$$

On any time interval where the total biomass $b=\sum_{i=1}^N x_i$ is positive, set $p_i=x_i/b$ and $\bar\mu(s,p)=\sum_{i=1}^N p_i\mu_i(s)$, where $p=(p_1,\ldots,p_N)$. The equations in these coordinates are

$$
\dot s=D(S_{in}-s)-\bar\mu(s,p)b,\qquad
\dot b=(\bar\mu(s,p)-D)b,\qquad
\dot p_i=p_i(\mu_i(s)-\bar\mu(s,p))\quad(1\le i\le N).
$$

## Depends on

- [The chemostat vector field](../vector-field.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, §2, equation (1) and Assumption 1; §3.1, equations (3)–(4) (preprint pp. 3–4). <https://doi.org/10.3934/dcdsb.2018314>
