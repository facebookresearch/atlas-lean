# Smallest minimal percolating sets of $F(t)$-bootstrap percolation on trees

**Model.** For a graph $G=(V,E)$ and a **percolation function** $F:\mathbb{N}\to\mathbb{N}$, $F(t)$-bootstrap percolation started from $A_0\subseteq V$ evolves by

$$A_{t+1}=A_t\cup\{v\in V:\ |N(v)\cap A_t|\ge F(t)\},$$

with final infected set $A_\infty$. It models a pathogen whose transmissibility changes over time by mutation: a node is infected at time $t$ once $F(t)$ neighbors are infected. A motivating choice is $F(t)=\big\lceil 1/\beta(t)\big\rceil$ with $\beta(t)=(b_0-b_f)(1-k)^t+b_f$, $0<k<1$. A **percolating set** satisfies $A_\infty=V$ in finite time; it is **minimal** if no proper subset percolates.

**Results.**
1. *(Reduction to classical thresholds.)* If $F$ attains its minimum $m=\min_tF(t)$ infinitely often, then $F(t)$-bootstrap percolation has the same final set as classical $m$-bootstrap percolation, hence the same critical initial-infection probability.

## Remarks

The source's claims beyond the statement above. Luo and Schaposnik claim that a greedy procedure on a finite rooted tree returns a percolating set of minimum size. Their printed Step 3(b) can lower the parent's deadline without checking whether the current initial set already infects the vertex in time (Section V.D, Step 3(b)). The claim is not used as a result above.

## Expansion

For item 1, $A_\infty$ is monotone in the threshold, so it is contained in the final set of $m$-bootstrap percolation; conversely any vertex that would become infected under threshold $m$ eventually sees a time with $F(t)=m$ and an unchanged infected neighborhood, so the two final sets coincide. In simulations, exponentially growing percolation functions require much larger minimal percolating sets than polynomial ones.

## Sources

- Yuyuan Luo and Laura P. Schaposnik, "Minimal percolating sets for mutating infectious diseases", Physical Review Research 2 (2020) 023001, Section II (Eq. (4)) and Section V.D, <https://doi.org/10.1103/PhysRevResearch.2.023001>; preprint arXiv:1911.01988, Definition 2, Proposition 4 and Theorem 23 (Sections 3 and 6).
