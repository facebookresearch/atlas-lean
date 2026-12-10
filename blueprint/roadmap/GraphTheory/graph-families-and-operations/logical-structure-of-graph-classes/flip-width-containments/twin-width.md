# Twin-width via red graphs

An **uncontraction sequence** of a nonempty finite simple graph $G$ starts with the one-part partition of $V(G)$ and ends with its singleton partition. At each step one part splits into two nonempty parts. At any partition, its **red graph** has the parts as vertices. Two distinct parts are adjacent in red exactly when there is both an edge and a nonedge of $G$ between them; edges inside a part play no role.

The twin-width of $G$ is the least $d\ge 0$ for which there is such a sequence with maximum red degree at most $d$ at every step. A class has bounded twin-width when one $d$ works for all its nonempty members. For complete graphs every pair of distinct parts is complete, so every red graph is edgeless and $d=0$ suffices.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, §7, definition of uncontraction sequences, red graphs and twin-width preceding Theorem 7.1.
