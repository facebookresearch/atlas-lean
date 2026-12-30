# Total Count eq sum

Let $b_s$ count rooted binary perfect phylogenies of sample size $s$. For each integer
$s \ge 2$,

$$b_s = 1 + \sum_{i=1}^{s-1} \tfrac12 b_{s-i} b_i + d_s,$$

where $d_s = b_{s/2}/2$ for even $s$ and $d_s = 0$ for odd $s$.

## Sources

- [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies* (§3, Proposition 1)](<https://arxiv.org/abs/2410.14915v1>) (not read; unverified).
