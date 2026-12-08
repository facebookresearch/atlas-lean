# Cycles inhibit the stochastic SIR epidemic

This page concerns the homogeneous stochastic SIR epidemic on symmetric regular graphs, where all individuals behave alike. It asks which $n$-regular symmetric contact graph makes an individual most likely to be infected or recovered by a given time, and so how cycles affect the spread.

Let $G = (V, E)$ be a locally finite graph with neighbourhoods $N_i$. Each individual $i$ is initially infected, susceptible or recovered/vaccinated with probabilities $1 - y_i - z_i$, $z_i$, $y_i$. If infected, $i$ has infectious period $\mu_i$ and makes contact with neighbour $j$ at time $\omega_{ji}$ after its infection, and the contact is infectious if $\omega_{ji} < \mu_i$. Assume:
- for each $i$ the family $\{-\mu_i\} \cup \{\omega_{ji} : j \in N_i\}$ is **associated**, i.e. $E[f g] \ge E[f]\,E[g]$ for all non-decreasing $f, g$ of these variables (independence is a special case);
- these families are mutually independent over $i$ and independent of the initial states.

In the **homogeneous model**, $G$ is connected, $n$-regular (every individual has $n \ge 2$ neighbours) and arc-transitive (symmetric): its automorphisms map any ordered pair of neighbours to any other. Individual behaviour is i.i.d.: the joint distribution of $i$'s initial state, $\mu_i$ and its contact times $\omega_{ji}$ ($j \in N_i$) is the same for every $i$ and symmetric in the $n$ contact times. So every edge has the same contact-time density $f(\tau) = h(\tau)\,P(\mu_j > \tau \mid \omega_{ij} = \tau)$, the density of the time, measured from $j$'s infection, at which $j$ makes an infectious contact to a neighbour $i$, where $h$ is the density of $\omega_{ij}$. By symmetry the probability that an individual is susceptible, or recovered, at time $t$ is the same for all individuals. The $n$-regular Bethe lattice is the infinite tree in which every vertex has $n$ neighbours.

**Theorem.** In the homogeneous model with bounded contact-time density, $\sup_{\tau \ge 0} f(\tau) < \infty$, on an $n$-regular arc-transitive graph, with i.i.d. individual behaviour, the probability that an individual is susceptible at time $t$ is smallest, and the probability that it is recovered is largest, on the $n$-regular Bethe lattice (infinite tree).

## Expansion

This follows by combining the message-passing bound on a general symmetric graph with exactness on the Bethe lattice, whose message-passing system is the same.

## Sources

- R. R. Wilkinson, F. G. Ball, K. J. Sharkey, "The relationships between message passing, pairwise, Kermack–McKendrick and stochastic SIR epidemic models", Journal of Mathematical Biology (2017), Section 3.2, Theorem 3, <https://doi.org/10.1007/s00285-017-1123-8>, PMCID PMC5641366.
