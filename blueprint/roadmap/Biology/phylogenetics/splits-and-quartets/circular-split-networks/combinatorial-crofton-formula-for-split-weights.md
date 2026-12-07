# Combinatorial Crofton formula for split weights

This page answers a question about a distance that is exactly circular for an ordering of the taxa. It asks how the weights of the interval splits of that ordering can be read back from the distance, using only a few of its entries.

**Setting.** Let $X$ be a set of $n$ taxa with an ordering $\theta = (x_1, \dots, x_n)$. A split $A|B$ is a bipartition of $X$ into non-empty parts; its split pseudometric is $\delta_{A|B}(i,j) = 1$ if $A|B$ separates $x_i$ and $x_j$ and $0$ otherwise. The splits compatible with $\theta$ are the interval splits

$$S_{pq} = \{x_p, \dots, x_q\} \mid X \setminus \{x_p, \dots, x_q\}, \qquad 1 < p \le q \le n.$$

Weights $\lambda_{pq} = \lambda_{S_{pq}} \ge 0$ define the circular metric $\hat d = \sum_{1 < p \le q \le n} \lambda_{pq}\, \delta_{S_{pq}}$. Let $A$ be the matrix with $A_{(ij), S} = \delta_S(i,j)$, so that $\hat d = A\lambda$, and let $A^{-1}$ be its inverse. A distance $d$ on $X$ is **exactly circular for $\theta$** if $d = A\lambda$ for some such non-negative weights $\lambda$. Write $d(x, y)$ for the distance between taxa $x$ and $y$, with $d(x, x) = 0$. Indices of $x$ are taken cyclically, so $x_0 = x_n$ and $x_{n+1} = x_1$.

**Theorem.** The inverse is the combinatorial Crofton formula: if $d$ is exactly circular for $\theta$, the weight of the interval split $\{x_p,\dots,x_q\}$ is
$$\lambda_{pq} = \tfrac12\big(d(x_{p-1}, x_q) + d(x_p, x_{q+1}) - d(x_{p-1}, x_{q+1}) - d(x_p, x_q)\big),$$
with indices taken cyclically.

## Expansion

An interval split separates $x_i$ from $x_j$ exactly when the interval contains one but not the other. So the four-term combination in the Crofton formula cancels every split except the one with endpoints exactly $p$ and $q$.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Section 4.1.2, Eqs 9–13, <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.
