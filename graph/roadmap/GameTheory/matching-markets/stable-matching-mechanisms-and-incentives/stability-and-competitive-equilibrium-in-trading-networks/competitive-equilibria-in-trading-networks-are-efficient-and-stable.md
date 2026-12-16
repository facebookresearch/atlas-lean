# Competitive equilibria in trading networks are efficient and stable

In a [trading network](trading-networks-with-transferable-utility.md), let $[\Psi; p]$ be a [competitive equilibrium](stability-and-competitive-equilibrium-in-trading-networks.md). Then:

1. $\Psi$ is efficient;
2. the outcome $\kappa([\Psi; p])$ is stable.

Neither statement needs any assumption on preferences.

## Depends on

- [Stability and competitive equilibrium in trading networks](stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

None beyond the statement prerequisites.

*Efficiency.* For any $\Xi \subseteq \Omega$, each agent has $U_i([\Psi; p]) \ge U_i([\Xi; p])$. Sum over all agents. Each trade's price is received by its seller and paid by its buyer, so the prices cancel, and $\sum_i u_i(\Psi) \ge \sum_i u_i(\Xi)$.

*Individual rationality.* Let $A = \kappa([\Psi; p])$. A feasible $Y \subseteq A_i$ has the prices $p$, so $U_i(Y) = U_i([\tau(Y); p]) \le U_i([\Psi; p]) = U_i(A)$. Hence $A_i \in C_i(A)$.

*No block.* Suppose a nonempty feasible $Z$, disjoint from $A$, blocks $A$. For $i \in a(Z)$, the set $Z \cup A$ is finite, so $C_i(Z \cup A)$ is nonempty; pick $Y^i$ in it.

- $Y^i$ contains the nonempty set $Z_i$, which $A_i$ does not. Since every choice contains $Z_i$, $A_i$ is not a choice. As $A_i$ is a candidate, $U_i(Y^i) > U_i(A)$.
- Every contract of $Y^i$ outside $Z$ lies in $A$ and carries the price $p$. So $U_i(Y^i) = U_i([\tau(Y^i); p]) + d_i$, where $d_i$ sums, over the contracts $(\omega, q) \in Z_i$, the term $q - p_\omega$ when $i$ sells $\omega$ and $p_\omega - q$ when $i$ buys it.
- The seller and the buyer of each contract of $Z$ are in $a(Z)$, so $\sum_{i \in a(Z)} d_i = 0$. Hence

    $$\sum_{i \in a(Z)} U_i([\tau(Y^i); p]) > \sum_{i \in a(Z)} U_i([\Psi; p]).$$

- So some agent $i$ has $U_i([\tau(Y^i); p]) > U_i([\Psi; p])$, and $\Psi_i \notin D_i(p)$, a contradiction.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 4.2, Theorem 3, Section 4.3, Theorem 5, and Appendix B, the proofs of Theorems 3 and 5. <https://doi.org/10.1086/673402>
