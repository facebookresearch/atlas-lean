# Multicast cost-sharing problem

A *multicast instance* consists of a tree on a set of vertices, which need not be finite, with a distinguished vertex, the *root*, at which the transmission originates, and a nonnegative real cost on each link; and a finite set of receivers, each located at a vertex and with a private value $u_j \ge 0$ for receiving the transmission. Receivers may share a vertex or be located at the root, and there may be no receivers at all.

## Remarks

The source's claims beyond the statement above. A cost-sharing mechanism chooses which receivers to serve and how much each pays. Welfare is the sum of the served receivers’ values less the cost of the union of their paths to the root, so a shared edge is counted only once (Feigenbaum, Papadimitriou and Shenker, Sections 2.1–2.2).

## Sources

- Herve Moulin and Scott Shenker, "Strategyproof Sharing of Submodular Costs: Budget Balance versus Efficiency", Economic Theory, 2001.
- Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast Transmissions", Journal of Computer and System Sciences 63 (2001), 21–41, Sections 2.1–2.2 (pp. 24–25); author version at <http://www.cs.yale.edu/homes/jf/FPS.pdf>, pp. 4–5.
- Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism Design", Algorithmic Game Theory, Cambridge University Press, 2007.
