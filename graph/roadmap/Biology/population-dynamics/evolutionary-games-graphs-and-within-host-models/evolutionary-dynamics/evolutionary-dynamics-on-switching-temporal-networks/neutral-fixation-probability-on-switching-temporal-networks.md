# Neutral fixation probability on switching temporal networks

**Setting.** $N\ge1$ individuals occupy the nodes of a network; residents have fitness $1$ and mutants fitness $r > 0$. Networks are undirected, with nonnegative edge weights, and every node has positive total edge weight; a node may have a loop, and then it is one of its own neighbours. Under *birth–death updating*, at each step an individual is chosen to reproduce with probability proportional to fitness and its offspring replaces a neighbour chosen with probability proportional to edge weight. In a *switching network* $(G_1, G_2, \tau)$ the contact network alternates between the static networks $G_1$ and $G_2$ on the same node set, every $\tau$ time steps (or at Markovian random times: after each time step it switches to the other network with probability $p$). Let $\rho$ be the fixation probability of a single mutant placed uniformly at random.

**Theorem.** If $r=1$ and the union of $G_1$ and $G_2$, whose edges have positive weight in at least one of them, is connected, then $\rho=1/N$ for every $\tau\ge1$. For switching at random times, $\rho=1/N$ for every $p\in(0,1]$, whichever network comes first.

## Sources

- Jnanajyoti Bhaumik and Naoki Masuda, "Fixation probability in evolutionary dynamics on switching temporal networks", *Journal of Mathematical Biology* 87 (2023), 64, <https://doi.org/10.1007/s00285-023-01987-5>. Preprint version: arXiv:2304.00170 (2023), Theorem 1, <https://doi.org/10.48550/arXiv.2304.00170>.
