# Flory–Stockmayer branching tree model of gelation

In Flory and Stockmayer's mean-field model of step-growth gelation, branch units of functionality $f \ge 3$ occupy the vertices of an $f$-regular tree (Bethe lattice) $T_f$ subject to independent bond percolation with branching probability $\alpha \in [0, 1]$, decomposing the open cluster of a root unit into $f$ rooted descendant subtrees.

**Definition.** Fix an integer branch-unit functionality $f \ge 3$ and a **branching probability** (bond occupation probability) $\alpha \in [0, 1]$. Under Flory and Stockmayer's mean-field assumptions (equal reactivity of all unreacted functional groups regardless of molecular size, and absence of intramolecular ring formation):

1. the potential connectivity of branch units is modeled as the infinite $f$-regular tree (Bethe lattice) $T_f$ rooted at a chosen branch unit $o \in T_f$ with $f$ neighboring sites $x_1, \dots, x_f$;
2. each edge of $T_f$ is open independently with probability $\alpha$ ($\mathrm{Bernoulli}(\alpha)$ bond percolation on $T_f$), and the **molecule** containing $o$ is its open connected component $C(o)$ in $T_f$;
3. for each $j \in \{1, \dots, f\}$, let $T_j$ be the rooted subtree of $T_f$ consisting of $x_j$ and all vertices whose shortest path to $o$ passes through $x_j$ (every vertex in $T_j$ has $f - 1$ children away from $o$), let $C_{T_j}(x_j)$ denote the open connected component of $x_j$ inside $T_j$, let $L_n(T_j)$ denote the set of vertices of $T_j$ at graph distance $n \ge 0$ from $x_j$, and define the **generation-$n$ open descendant count** by

    $$
    Z_n^{(j)} = \big|C_{T_j}(x_j) \cap L_n(T_j)\big| \qquad (n \ge 0).
    $$

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Das and A. A. Deniz, "Topological Considerations in Biomolecular Condensation", *Biomolecules* 13(1) (2023), 151, <https://doi.org/10.3390/biom13010151> (PMC9855981): Section "2.2. Percolation Approach: Gelation and Phase Separation", Eqs. (1)–(3) (Flory–Stockmayer equal reactivity and no-cyclization assumptions, branching probability $\alpha$, gelation modeled as random bond percolation on a Bethe lattice of functionality $f$).
- A. Yadin, *Percolation* (lecture notes, Ben-Gurion University of the Negev, <https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf>): Section 5.4 "Percolation on Regular Trees", Proposition 5.7 and proof of Theorem 5.8 (decomposition of $T_d$ at root $o$ into $d$ descendant subtrees $T_1, \dots, T_d$ and level-$n$ cluster counts $|C(o) \cap T_n|$).
- C. Wen, R. Odle and S. Cheng, "Molecular Weight Distribution of Branched Polymers: Comparison between Monte Carlo Simulation and Flory-Stockmayer Theory", *Polymers* 15(7) (2023), 1791, <https://doi.org/10.3390/polym15071791> (PMC10097263): Introduction (Flory's equal-reactivity and no-cyclization assumptions).
