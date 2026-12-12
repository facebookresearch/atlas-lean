# Multicast cost-sharing problem

A *multicast instance* consists of a tree on a set of vertices, which need not be finite, with a distinguished vertex, the *root*, at which the transmission originates, and a nonnegative real cost on each link; and a finite set of receivers, each located at a vertex and with a private value $u_j \ge 0$ for receiving the transmission. Receivers may share a vertex or be located at the root, and there may be no receivers at all.

## Remarks

The source's claims beyond the statement above. Feigenbaum, Papadimitriou and Shenker write that "for each subset $R \subseteq P$, the multicast tree $T(R)$ is merely the minimal subtree of $T(P)$ required to reach the elements in $R$", that "The cost of the tree $T(R)$ reaching a set of receivers $R$ is $c(T(R))$, and the overall welfare, or net worth, is $NW(R) = u_R - c(T(R))$, where $u_R = \sum_{i \in R} u_i$ and $c(T(R)) = \sum_{l \in T(R)} c(l)$" (Section 2.1), and that "Cost-sharing mechanisms are defined by the functions $x_i(u)$ and $\sigma_i(u)$. For a given cost-sharing mechanism, define $R(u) = \{i \in P \mid \sigma_i(u) = 1\}$, the receiver set, to be the set of users selected to receive the transmission at a given utility profile $u$." (Section 2.2).

## Sources

- Herve Moulin and Scott Shenker, "Strategyproof Sharing of Submodular Costs: Budget Balance versus Efficiency", Economic Theory, 2001.
- Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast Transmissions", Journal of Computer and System Sciences 63 (2001), 21–41, Sections 2.1–2.2 (pp. 24–25); author version at <http://www.cs.yale.edu/homes/jf/FPS.pdf>, pp. 4–5.
- Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism Design", Algorithmic Game Theory, Cambridge University Press, 2007.
