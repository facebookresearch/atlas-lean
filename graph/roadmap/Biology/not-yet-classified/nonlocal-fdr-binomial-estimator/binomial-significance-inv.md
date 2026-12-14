# Inverse binomial significance function

For a number $N$ of trials, a real $C$, a level
$\alpha$ and a count $x$,

$$S_C^{-1}(\alpha; x) = \inf\{\Pi \in [0,1] : \alpha \le S_C(\Pi; x)\},$$

where $S_C$ is the binomial significance function (`binomialSignificance`), and
$S_C^{-1}(\alpha; x) = 0$ when no $\Pi \in [0,1]$ has $\alpha \le S_C(\Pi; x)$.

## Sources

- introduced here, for the inverse significance function $S_C^{-1}$ of D. R. Bickel, *Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2, equation (6), which defines it by $S_C^{-1}(S_C(\Pi; x); x) = \Pi$.
