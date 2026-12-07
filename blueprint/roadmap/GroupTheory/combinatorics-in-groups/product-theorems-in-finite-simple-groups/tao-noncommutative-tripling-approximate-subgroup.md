# Tao's non-commutative tripling-to-approximate-subgroup theorem

If a finite nonempty subset $A$ of a group $G$ has bounded tripling $|A^3| \le K |A|$ ($K \ge 1$), then for an absolute constant $C \ge 1$, $\tilde{A} = A \cup A^{-1} \cup \{1\}$ satisfies $|\tilde{A}^m| \le (CK)^{Cm} |A|$ and $H = \tilde{A}^2$ is a $(CK)^C$-approximate subgroup containing $A$.

There exists an absolute constant $C \ge 1$ such that the following holds for every group $G$, every real $K \ge 1$, and every finite nonempty subset $A \subseteq G$ satisfying the small-tripling bound $|A^3| \le K |A|$. Let $\tilde{A} := A \cup A^{-1} \cup \{1\}$. Then:

1. For every integer $m \ge 1$, the $m$-fold product set satisfies $|\tilde{A}^m| \le (C K)^{C m} |A|$ (non-commutative Ruzsa–Plünnecke growth control from tripling).
2. The set $H := \tilde{A}^2$ is a $(C K)^C$-approximate subgroup of $G$ (meaning $1 \in H$, $H^{-1} = H$, and $H^2$ is covered by at most $(C K)^C$ left translates of $H$) of cardinality $|H| \le (C K)^C |A|$ containing $A$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The factor $C$ inside $(CK)^C$ is necessary at $K = 1$: for $G = \mathbb{Z}/3\mathbb{Z}$ and a singleton $A = \{x\}$ with $x \ne 0$, one has $|A^3| = |A| = 1$ while $|\tilde{A}| = 3$. Tripling $|A^3| \le K|A|$ cannot be weakened to doubling $|A^2| \le K|A|$ in general non-abelian groups, as recorded at [Small doubling does not imply small tripling](../../../Combinatorics/additive-combinatorics/sumsets-inverse-theorems/small-doubling-and-small-tripling/small-doubling-implies-small-tripling-re.md).

## Sources

- T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5) (2008), 547–594, Theorem 3.9 and Corollary 3.11, [DOI: 10.1007/s00493-008-2271-7](https://doi.org/10.1007/s00493-008-2271-7).
