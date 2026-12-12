# Critical control effort on targeted entries

When a control measure scales down the targeted entries of a next-generation matrix by a common factor, one asks how large the reduction must be to bring the system below threshold. This page answers that question in terms of the target reproduction number.

**Setting.** Let $K = [k_{ij}] \in \mathbb{R}^{n\times n}$ be a nonnegative next-generation matrix, $k_{ij}$ the expected number of new infections of type $i$ produced by one infected of type $j$. Let $S \subseteq \{1,\dots,n\}^2$ be a set of entries targeted by a control measure, let $K_S$ be the matrix with $(K_S)_{ij} = k_{ij}$ for $(i,j) \in S$ and $0$ otherwise, and let $I$ be the $n\times n$ identity matrix. Assume $\rho(K - K_S) < 1$, and let $T_S = \rho\big(K_S\,(I - K + K_S)^{-1}\big) > 0$ be the target reproduction number. For $\varepsilon \in [0,1]$, reducing every targeted entry by the common factor $1-\varepsilon$ gives the matrix $K_\varepsilon = (1-\varepsilon)K_S + (K - K_S)$. The system is below threshold when $\rho(K_\varepsilon) < 1$.

**Theorem.** Reducing every targeted entry by a common factor $1 - \varepsilon$ with $\varepsilon > 1 - 1/T_S$ brings the system below threshold, so $1 - 1/T_S$ is the critical control effort on the targeted entries.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Proof depends on

- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Expansion

Scaling $K_S$ by $1-\varepsilon$ scales $T_S$ by $1 - \varepsilon$, so the controlled target reproduction number $(1-\varepsilon)T_S$ is below $1$ exactly when $\varepsilon > 1 - 1/T_S$. For a perfect vaccine given to a fraction $p$ of a single-type population, $T_S = R_0$ and the rule $p > 1 - 1/R_0$ is recovered.

## Sources

- P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious Disease Modelling 2(3) (2017) 288–303, Section 4.1, <https://doi.org/10.1016/j.idm.2017.06.002> (PMC6002118).
- M. G. Roberts and J. A. P. Heesterbeek, "A new method for estimating the effort required to control an infectious disease", Proc. R. Soc. Lond. B 270 (2003) 1359–1364.
- Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche, "Extending the type reproduction number to infectious disease control targeting contacts between types", J. Math. Biol. 67 (2013) 1067–1082.
