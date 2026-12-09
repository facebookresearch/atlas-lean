# Consistency of the weighted median MR estimator under a valid-weight margin

Fix $J \ge 1$ genetic variants. For each sample size $N$, let $\hat\beta_{j} = \hat\beta_{Yj} / \hat\beta_{Xj}$, with SNP–exposure and SNP–outcome associations $\hat\beta_{Xj}$ and $\hat\beta_{Yj}$, be the ratio estimate of variant
$j$, where $\hat\beta_{Xj} \ne 0$ almost surely, and $w_j > 0$ its normalized weight ($\sum_{j=1}^J w_j = 1$) almost surely, all depending on $N$, and let
$\hat\beta_{\mathrm{WM}}$ be the [interpolated weighted median estimator](weighted-median-mr-estimator.md)
computed from them. Suppose that, as $N \to \infty$, $w_j \xrightarrow{p} w_j^\infty$ for every $j$, where
$w_j^\infty \ge 0$ are constants with $\sum_{j=1}^J w_j^\infty = 1$, and let
$V \subseteq \{1, \dots, J\}$ be a set of valid instruments: $\hat\beta_j \xrightarrow{p} \beta$ for every
$j \in V$, while the estimates of the variants outside $V$ are arbitrary.

If the valid instruments carry a limiting weight

$$\sum_{j \in V} w_j^\infty > \frac{1 + \max_{1 \le j \le J} w_j^\infty}{2},$$

then $\hat\beta_{\mathrm{WM}} \xrightarrow{p} \beta$.

A strict majority of valid weight, $\sum_{j \in V} w_j^\infty > 1/2$, does not suffice for the interpolated
estimator. Bowden et al. (2016), Web Appendix 1, already distinguish the empirical weighted median from the
mid-point interpolated one, give a counterexample to consistency under a valid-weight majority alone for the
latter, and give a guarantee when no variant carries more than 10% of the weight and at least 55% of it is valid.

## Expansion

Statement prerequisites:

- [Weighted median Mendelian randomization estimator](weighted-median-mr-estimator.md)

## Sources

- J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator", Genetic Epidemiology 40 (2016), 304–314, <https://doi.org/10.1002/gepi.21965> (PMC4849733). Web Appendix 1 (empirical versus mid-point interpolated median, a counterexample to majority-only consistency for the latter, and the guarantee under a 10% maximum weight with 55% valid weight); the source does not state the margin above in this general form.
