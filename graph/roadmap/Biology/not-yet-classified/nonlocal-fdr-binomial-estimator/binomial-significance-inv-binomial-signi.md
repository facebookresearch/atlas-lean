# The inverse binomial significance function inverts the significance function

Let $N$ be
a number of trials and $C \in [0,1]$, and let $x$ be a count with $C < 1$ and $x < N$, or with
$0 < C$ and $1 \le x \le N$. Then for every success probability $\Pi \in [0,1]$,

$$S_C^{-1}\bigl(S_C(\Pi; x); x\bigr) = \Pi,$$

where $S_C$ is the binomial significance function (`binomialSignificance`) and $S_C^{-1}$ its
inverse (`binomialSignificanceInv`).

## Sources

- derived here, for equation (6) of D. R. Bickel, *Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2, where this identity defines $S_C^{-1}$.
