# Target reproduction number of a set of entries

A control measure may act on only some entries of a next-generation matrix, for instance on contacts between particular host types. This page defines the reproduction number attached to such a set of targeted entries.

**Setting.** Let $K = [k_{ij}] \in \mathbb{R}^{n\times n}$ be a nonnegative next-generation matrix, $k_{ij}$ the expected number of new infections of type $i$ produced by one infected of type $j$, and $R_0 = \rho(K)$ its spectral radius. Let $S \subseteq \{1,\dots,n\}^2$ be a set of entries targeted by a control measure, and let $K_S$ be the matrix with $(K_S)_{ij} = k_{ij}$ for $(i,j) \in S$ and $0$ otherwise. Let $I$ denote the $n\times n$ identity matrix.

**Definition.** If $\rho(K - K_S) < 1$, the target reproduction number is $T_S = \rho\big(K_S\,(I - K + K_S)^{-1}\big)$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

Since $\rho(K - K_S) < 1$, the Neumann series $(I - (K - K_S))^{-1} = \sum_{m \ge 0}(K - K_S)^m$ converges and is nonnegative. The matrix $K_S (I - K + K_S)^{-1}$ counts infections produced through a targeted entry after any number of generations through untargeted entries only, so $T_S$ is the reproduction number of "targeted generations".

## Sources

- P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious Disease Modelling 2(3) (2017) 288–303, Section 4.1, <https://doi.org/10.1016/j.idm.2017.06.002> (PMC6002118).
- Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche, "Extending the type reproduction number to infectious disease control targeting contacts between types", J. Math. Biol. 67 (2013) 1067–1082.
