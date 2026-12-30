# Expected introgressed ancestry from the nearest selected site

Fix a neutral site and order the $I\ge 0$ exons in its window by distance, with indices $0,\ldots,I-1$ starting at the nearest. Let $p_0,s,\mu,l_i,r_i$ be real, with $0\le s<1$, $0\le r_i\le 1/2$ and $0\le\mu l_i\le 1$ for each $i$. Here $l_i$ represents exon length and $r_i$ the recombination fraction to the neutral site. The model takes the exons to contain a selected site independently, with probabilities $q_i=\mu l_i$ exactly.

The probability that exon $i$ is the nearest selected exon is $q_i\prod_{j<i}(1-q_j)$. The probability that none is selected is $\prod_j(1-q_j)$.

**Single-pulse model.** Use $h=r_i$ for an autosome and $h=2r_i/3$ for the X chromosome. For each exon and each of these two choices, let the real linked and escaped amounts start at $L_0=p_0$, $E_0=0$ and satisfy, for all integers $t\ge 0$,

$$
L_{t+1}=(1-s)(1-h)L_t,\qquad E_{t+1}=E_t+hL_t.
$$

If $i$ is the nearest selected exon, the value at the neutral site at time $t$ is $L_t+E_t$ for that exon. If none is selected, the value is $p_0$. The initial frequency $p_0$ may be any real number in these identities.

Write $f(r,s,t)$ for the corresponding [gene flow factor](gene-flow-factor-after-a-single-admixture-pulse.md). With $h=r$ or $h=2r/3$ respectively and $c=(1-s)(1-h)$, it equals $1$ if $r+s=0$ and otherwise equals $c^t+h(1-c^t)/(1-c)$.

For either chromosome and every integer $t\ge 0$, the expected value is $p_0 g$, where

$$
g=\sum_{i=0}^{I-1}\mu l_i\prod_{j<i}(1-\mu l_j)\,f(r_i,s,t)+\prod_{j=0}^{I-1}(1-\mu l_j).
$$

For $I=0$ the sum is empty and the last product is one.

**Least-squares fit.** Take $n\ge 1$ sites with arbitrary real observations $y_k$ and any finite number of exons at each site. Fix an integer $t\ge 0$ and real $s',\mu'$ with $0\le s'<1$. At every site $k$ take real data $l_{ki},r_{ki}$ with $0\le\mu' l_{ki}\le 1$ and $0\le r_{ki}\le 1/2$. For either choice of factor, write $g_k$ for the expression above with these data and $s',\mu'$ in place of $s,\mu$.

A real number $p$ minimizes $\sum_{k=1}^n(y_k-pg_k)^2$ over all real numbers if and only if

$$
p=\frac{\sum_{k=1}^n y_k g_k}{\sum_{k=1}^n g_k^2}.
$$

## Sources

- I. Jurić, S. Aeschbacher and G. Coop, "The strength of selection against Neanderthal introgression", PLoS Genetics 12 (2016), e1006340, Methods ("Model", Equations 1–5; "Inference procedure", Equations 6–7) (not read; unverified), <https://doi.org/10.1371/journal.pgen.1006340> (PMC5100956).
