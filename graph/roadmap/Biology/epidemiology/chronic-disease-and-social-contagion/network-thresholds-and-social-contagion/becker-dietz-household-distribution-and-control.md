# Becker–Dietz effect of household distribution on transmission and control

For a highly infectious disease that infects every susceptible member of an infected household, the household reproduction number uses the size-biased household distribution, and vaccinating random individuals reduces it at least as much as vaccinating whole households at the same coverage.

Let a fraction $h_n$ of households have size $n\ge 1$, with mean household size $\mu_H=\sum_n nh_n$ and $\sum_n n^2h_n<\infty$. An infected individual makes on average $\mu_G>0$ infectious global contacts with uniformly random individuals, and within a household every susceptible member of an infected household is infected. Vaccination is perfect and given either to a random fraction $v\in[0,1)$ of individuals or to all members of a random fraction $v$ of households.

**Theorem (Becker and Dietz, 1995).** Under the hypotheses above, the household reproduction numbers without vaccination, under household vaccination, and under individual vaccination are

$$
R_*=\mu_G\,\frac{\sum_n n^2h_n}{\mu_H},\qquad R_{\mathrm{hh}}(v)=(1-v)R_*,\qquad R_{\mathrm{ind}}(v)=\mu_G(1-v)\sum_n\frac{nh_n}{\mu_H}\bigl(1+(n-1)(1-v)\bigr),
$$

For every $v\in[0,1]$, $R_{\mathrm{ind}}(v)\le R_{\mathrm{hh}}(v)$, with strict inequality for $v\in(0,1)$ whenever $h_n>0$ for some $n\ge 2$, because $1+(n-1)(1-v)<n$ in that case. Consequently, if $R_*\le 1$ no vaccination is needed; if $R_*>1$, the critical household coverage is $1-1/R_*$, the critical individual coverage $v_{\mathrm{ind}}=\min\{v:R_{\mathrm{ind}}(v)\le 1\}$ satisfies $v_{\mathrm{ind}}\le 1-1/R_*$, and the inequality is strict whenever some household has size at least two.

## Depends on

None.

## Proof depends on

- [Threshold for epidemics with two levels of mixing](../../reproduction-numbers/household-reproduction-number-and-threshold/stochastic-epidemic-thresholds/ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Household epidemic with complete within-household spread and global contacts; size-biased household of a case.
2. Household reproduction numbers under no vaccination, household vaccination and individual vaccination.
3. Comparison inequality and critical coverages.

## Sources

- [N. G. Becker and K. Dietz, *The effect of household distribution on transmission and control of highly infectious diseases*, Mathematical Biosciences 127 (1995), 207-219](https://doi.org/10.1016/0025-5564(94)00055-5)
