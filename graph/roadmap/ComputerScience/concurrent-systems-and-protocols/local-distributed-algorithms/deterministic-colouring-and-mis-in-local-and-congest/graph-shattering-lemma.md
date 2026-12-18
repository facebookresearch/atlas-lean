# Graph shattering after a randomized pre-shattering phase

Let $G = (V, E)$ be a finite simple graph with $n$ vertices and maximum degree $\Delta \ge 2$, and write $d(u, v)$ for the distance between vertices $u$ and $v$ in $G$, with $d(u, v) = \infty$ when they lie in different components. Fix a real number $c_1 \ge 1$ and an integer $c_2 \ge 1$. Every vertex $w$ draws a random value $\omega_w$ from a probability space of its own, the values of different vertices being independent, and $B \subseteq V$ is a random set, a function of all of these values. Suppose that, for every vertex $v$, the event $v \in B$ is measurable, has probability at most $\Delta^{-c_1}$, and is decided by the values $\omega_u$ of the vertices $u$ with $d(u, v) \le c_2$ alone. Let $H = G^{[2c_2+1,\, 4c_2+2]}$ be the graph on $V$ in which $u$ and $v$ are adjacent exactly when $2c_2 + 1 \le d(u, v) \le 4c_2 + 2$, both bounds included. Then for every real number $c_3 < c_1 - 4c_2 - 3 - \log_\Delta 4$, with probability at least $1 - n^{-c_3}$ both of the following hold:

- (P1) there is no set $U \subseteq B$ of vertices that are pairwise at distance at least $2c_2 + 1$ in $G$ such that $H[U]$ is connected and $\lvert U \rvert \ge \log_\Delta n$;
- (P2) no connected component of $G[B]$ has more than $C \log_\Delta n \cdot \Delta^{2c_2}$ vertices, where $C > 0$ is a constant that depends only on $c_1$, $c_2$ and $c_3$.

## Remarks

The source's claims beyond the statement above. Fischer and Ghaffari state (P1) for every connected component of $H[B]$ and every $c_3<c_1-4c_2-2$; their union bound gives the form above.

## Sources

- M. Fischer, M. Ghaffari, "Sublogarithmic Distributed Algorithms for Lovász Local Lemma, and the Complexity Hierarchy", DISC 2017, arXiv:1705.04840, Lemma 2.3 (The Shattering Lemma) and its proof in Appendix A.2. In arXiv:1705.04840v2, the version read, Lemma 2.3 (p. 4) states (P1) for every connected component of $H[B]$ and allows every $c_3 < c_1 - 4c_2 - 2$. It leaves implicit that different vertices' randomness is independent, which its proof (Appendix A.2, p. 17) uses; that proof justifies its bound on the probability that a tree of $H$ lies in $B$ by the tree's vertices being pairwise at distance at least $2c_2 + 1$. The forms of (P1) and of the range of $c_3$ above are derived here from that proof's union bound, taken over such trees only.
- L. Barenboim, M. Elkin, S. Pettie, J. Schneider, "The Locality of Distributed Symmetry Breaking", Journal of the ACM 63(3) (2016); FOCS 2012.
- M. Ghaffari, "An Improved Distributed Algorithm for Maximal Independent Set", SODA 2016, arXiv:1506.05093, Lemmas 4.1 and 4.2.
