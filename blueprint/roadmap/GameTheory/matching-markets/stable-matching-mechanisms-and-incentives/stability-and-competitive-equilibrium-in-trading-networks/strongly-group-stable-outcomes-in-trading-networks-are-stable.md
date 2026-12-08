# Strongly group stable outcomes in trading networks are stable

In a [trading network](trading-networks-with-transferable-utility.md), every [strongly group stable](stability-and-competitive-equilibrium-in-trading-networks.md) outcome is stable.

## Depends on

- [Stability and competitive equilibrium in trading networks](stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

None beyond the statement prerequisites.

Let $A$ be strongly group stable, and suppose a nonempty feasible $Z$, disjoint from $A$, blocks $A$ in the sense of stability.

- For $i \in a(Z)$, pick $Y \in C_i(Z \cup A)$, which exists because $Z \cup A$ is finite. Then $Z_i \subseteq Y$. As $A_i$ is a candidate and does not contain the nonempty $Z_i$, it is not a choice, so $U_i(Y) > U_i(A)$.
- Let $Y^i = Y \cup Z$. The contracts of $Y$ involve $i$, and those of $Z$ outside $Z_i$ do not, so they have no trade in common with $Y$. Hence $Y^i$ is feasible, $Y^i \subseteq Z \cup A$, $Z \subseteq Y^i$, and $U_i(Y^i) = U_i(Y) > U_i(A)$.
- So $Z$ is a strong group block of $A$, a contradiction.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 5.1, the first part of Theorem 8. <https://doi.org/10.1086/673402>
