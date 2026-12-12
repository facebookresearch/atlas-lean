# Threshold equivalence of the target reproduction number and R_0

A reproduction number built from only the targeted entries of a next-generation matrix guides control only if it tells whether the disease can invade. This page compares the target reproduction number with the basic reproduction number as threshold quantities.

**Setting.** Let $K = [k_{ij}] \in \mathbb{R}^{n\times n}$ be a nonnegative next-generation matrix, $k_{ij}$ the expected number of new infections of type $i$ produced by one infected of type $j$, and $R_0 = \rho(K)$ its spectral radius. $K$ is irreducible if for all $i \ne j$ there are indices $i = i_0, i_1, \dots, i_m = j$ with $k_{i_{l-1} i_l} > 0$ for $l = 1, \dots, m$. Let $S \subseteq \{1,\dots,n\}^2$ be a set of entries targeted by a control measure, let $K_S$ be the matrix with $(K_S)_{ij} = k_{ij}$ for $(i,j) \in S$ and $0$ otherwise, and let $I$ be the $n\times n$ identity matrix. Assume $\rho(K - K_S) < 1$, and let $T_S = \rho\big(K_S\,(I - K + K_S)^{-1}\big)$ be the target reproduction number.

**Theorem.** If $K$ is irreducible, then $T_S = 1$ ($> 1$) if and only if $R_0 = 1$ ($> 1$). Hence, by trichotomy, $T_S < 1$ if and only if $R_0 < 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Expansion

Scaling $K_S$ by $1-\varepsilon$ scales $T_S$ by $1 - \varepsilon$. The equivalence follows from a Perron–Frobenius comparison of $\rho(K)$ with $\rho\big((1-\varepsilon)K_S + K - K_S\big)$ at $\varepsilon = 0$ and at the critical value.

## Sources

- P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious Disease Modelling 2(3) (2017) 288–303, Section 4.1: "Note that if $K$ is irreducible, then $T_S = 1$ ($> 1$) if and only if $\mathcal{R}_0 = 1$ ($> 1$) (Roberts and Heesterbeek, 2003, Shuai et al., 2013).", <https://doi.org/10.1016/j.idm.2017.06.002> (PMC6002118).
- M. G. Roberts and J. A. P. Heesterbeek, "A new method for estimating the effort required to control an infectious disease", Proc. R. Soc. Lond. B 270 (2003) 1359–1364.
- Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche, "Extending the type reproduction number to infectious disease control targeting contacts between types", J. Math. Biol. 67 (2013) 1067–1082.
