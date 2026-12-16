# Galton–Watson law for percolation on a regular tree

In independent $\mathrm{Bernoulli}(\alpha)$ bond percolation on a rooted descendant subtree of an $f$-regular tree ($f \ge 3$), the sequence of generation-$n$ open descendant counts $(Z_n^{(j)})_{n \ge 0}$ is a Galton–Watson branching process with offspring distribution $\mathrm{Binomial}(f - 1, \alpha)$ and mean offspring number $\alpha(f - 1)$.

**Setting.** Work in the [Flory–Stockmayer branching tree model of gelation](flory-stockmayer-branching-tree-model.md) with integer functionality $f \ge 3$, branching probability $\alpha \in [0, 1]$, rooted descendant subtree $T_j$ ($j \in \{1, \dots, f\}$), and generation-$n$ open descendant counts $Z_n^{(j)} = |C_{T_j}(x_j) \cap L_n(T_j)|$ for $n \ge 0$.

**Lemma.** For every $j \in \{1, \dots, f\}$, the sequence $(Z_n^{(j)})_{n \ge 0}$ is a Galton–Watson branching process starting at $Z_0^{(j)} = 1$ with offspring distribution $\mathrm{Binomial}(f - 1, \alpha)$ and mean offspring number $m = \alpha(f - 1)$.

## Depends on

- [Flory–Stockmayer branching tree model of gelation](flory-stockmayer-branching-tree-model.md)

## Proof depends on

- [Flory–Stockmayer branching tree model of gelation](flory-stockmayer-branching-tree-model.md)

## Sources

- A. Yadin, *Percolation* (lecture notes, Ben-Gurion University of the Negev, <https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf>): Section 5.4 "Percolation on Regular Trees", Proposition 5.7 (generation counts $(|C(o) \cap T_n|)_n$ on a rooted $d$-regular tree form a Galton–Watson process with $\mathrm{Bin}(d - 1, p)$ offspring distribution).
- D. Das and A. A. Deniz, "Topological Considerations in Biomolecular Condensation", *Biomolecules* 13(1) (2023), 151, <https://doi.org/10.3390/biom13010151> (PMC9855981): Section "2.2. Percolation Approach: Gelation and Phase Separation", Eq. (3) (each Bethe-lattice site of functionality $f$ branches into $f - 1$ subbranches).
