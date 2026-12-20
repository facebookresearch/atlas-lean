# Type reproduction number as a target reproduction number

A control measure may target whole host types instead of single entries of the next-generation matrix, by acting on their susceptibility (rows) or their infectivity (columns). This page relates the target reproduction number of such a set of entries to the older type reproduction number.

**Setting.** Let $K = [k_{ij}] \in \mathbb{R}^{n\times n}$ be a nonnegative next-generation matrix, $k_{ij}$ the expected number of new infections of type $i$ produced by one infected of type $j$. Let $S \subseteq \{1,\dots,n\}^2$ be a set of entries targeted by a control measure, let $K_S$ be the matrix with $(K_S)_{ij} = k_{ij}$ for $(i,j) \in S$ and $0$ otherwise, and let $I$ be the $n\times n$ identity matrix. If $\rho(K - K_S) < 1$, the target reproduction number is $T_S = \rho\big(K_S\,(I - K + K_S)^{-1}\big)$. For a set $A \subseteq \{1,\dots,n\}$ of types, let $P_A$ be the diagonal matrix with $(P_A)_{ii} = 1$ for $i \in A$ and $0$ otherwise. The type reproduction number of Roberts and Heesterbeek for $A$ is the expected number of new infections of types in $A$ produced by one infected of a type in $A$, counting infections caused directly or through chains of infection that pass only through types outside $A$. When $\rho((I - P_A)K) < 1$ it is $T_A = \rho\big(P_A K\,(I - (I - P_A)K)^{-1}\big)$.

**Theorem.** Suppose $\rho(K - K_S) < 1$. If $S$ consists of all entries of one or more rows (or columns) of $K$, $T_S$ is the type reproduction number of Roberts and Heesterbeek: $T_S = T_A$, where $A$ is the set of indices of those rows (or columns).

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Proof depends on

- [Target reproduction number of a set of entries](target-reproduction-number-of-a-set-of-entries.md)

## Sources

- P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious Disease Modelling 2(3) (2017) 288–303, Section 4.1, <https://doi.org/10.1016/j.idm.2017.06.002> (PMC6002118).
- M. G. Roberts and J. A. P. Heesterbeek, "A new method for estimating the effort required to control an infectious disease", Proc. R. Soc. Lond. B 270 (2003) 1359–1364.
- Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche, "Extending the type reproduction number to infectious disease control targeting contacts between types", J. Math. Biol. 67 (2013) 1067–1082.
