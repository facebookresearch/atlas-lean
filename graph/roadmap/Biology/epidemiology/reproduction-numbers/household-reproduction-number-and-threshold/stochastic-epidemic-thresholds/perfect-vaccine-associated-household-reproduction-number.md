# Perfect-vaccine-associated household reproduction number

Consider the [households epidemic with two levels of mixing](ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md), with household reproduction number $R_*$, whose threshold value is one.

If $R_*>1$, fix the critical proportion $p_C\in[0,1)$ of the population whose vaccination with a perfect vaccine reduces $R_*$ to one, when individuals are selected uniformly at random. A perfect vaccine is 100% effective. The perfect-vaccine-associated reproduction number is defined by

$$
R_V=\frac{1}{1-p_C}.
$$

If $R_*\le1$, define $R_V=1$.

## Depends on

- [Threshold for epidemics with two levels of mixing](ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md)

## Expansion

- Define the household reproduction number $R_*$ of the uniformly vaccinated household model as a function of the vaccinated proportion, using the linked threshold page's $R_*$ with vaccinated parameters, and show that for $R_*>1$ there is a unique proportion $p_C$ reducing it to one. The definition above uses $p_C$ only through that step.

## Sources

- F. Ball, L. Pellis and P. Trapman, *Reproduction numbers for epidemic models with households and other social structures II: Comparisons and implications for vaccination*, Mathematical Biosciences 274 (2016), 108–139. <https://doi.org/10.1016/j.mbs.2016.01.006> Accepted author version, <https://arxiv.org/abs/1410.4469v2>, Section 2.7, "The perfect and leaky vaccine-associated reproduction numbers", defining display for $R_V$ and final paragraph setting $R_V=1$ when $R_*\le1$.
