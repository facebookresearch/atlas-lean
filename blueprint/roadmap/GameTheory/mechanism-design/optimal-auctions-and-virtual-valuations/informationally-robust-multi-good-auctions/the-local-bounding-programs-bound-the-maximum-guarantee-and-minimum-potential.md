# The local bounding programs bound the maximum guarantee and minimum potential

In the setting of [maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md), for every $k \in \mathbb N$ the values $W$ of the [local bounding programs](local-bounding-programs-for-guarantees-and-potentials.md) satisfy

$$
W(\text{UB-P-}k) \ge W(\text{MIN-P}) \ge W(\text{MAX-G}) \ge W(\text{LB-G-}k).
$$

Moreover, if $m$ solves (LB-G-k) then $G(X(k), m) \ge W(\text{LB-G-}k)$, and if $\sigma$ solves (UB-P-k) then $P(X(k), \sigma) \le W(\text{UB-P-}k)$.

## Proof sketch

The middle inequality is $G(M) \le W(M, I, b) \le P(I)$ for any equilibrium. For the lower bound, the guarantee of a mechanism on $X(k)$ is the minimum welfare over Bayes correlated equilibria, a linear program; its dual with multiplier $k - 1$ on each local upward obedience constraint and $0$ on the others gives the strategic virtual objective. For the upper bound, participation security implies interim individual rationality, so by the revelation principle the potential is at most the value of a direct-mechanism linear program; its dual with multipliers $k$ on local downward truthtelling, $1$ at the top and $k$ on the lowest participation constraint, summed by parts, gives the informational virtual objective.

## Depends on

- [Maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md)
- [Local bounding programs for guarantees and potentials](local-bounding-programs-for-guarantees-and-potentials.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 3.2, Theorem 1 (p. 1402); proof in Appendix A.1, Lemma 2 (pp. 1428–1431).
