# Bafna and Bansal's conflict-graph lower bounds on the number of recombination events

The number of nontrivial connected components of the conflict graph of a set of binary sequences, computable in time $O(nm^2)$, is a lower bound on the minimum number of recombination events in any history.

Let $M$ be a binary $n \times m$ matrix whose rows are sequences and whose columns are sites in a fixed linear order, evolving under the infinite-sites model with recombination events that each have a single breakpoint. Two sites conflict if all four gametes $00$, $01$, $10$, $11$ occur among the rows restricted to them. The conflict graph $G(M)$ has the sites as vertices and an edge between each conflicting pair; a connected component is nontrivial if it has at least two vertices. Let $R_c(M)$ be the number of nontrivial components and $R_{\min}(M)$ the minimum number of recombination events in an ancestral recombination graph that derives $M$.

**Theorem (Bafna and Bansal, 2004).** For every binary matrix $M$,

$$
R_{\min}(M) \ge R_c(M),
$$

and $R_c(M)$ can be computed in time $O(nm^2)$. The proof passes through the history bound $R_s$ of Myers and Griffiths: Bafna and Bansal show $R_c \le R_s \le R_{\min}$. In many data sets $R_c$ exceeds the haplotype bound $R_h$, whose published algorithms have worst-case exponential running time, and $R_c$ is a different bound from the interval-based Hudson-Kaplan bound $R_m$.

## Depends on

- [Four-gamete condition for two sites](../../hudson-kaplan-bound-on-recombination-events/four-gametes.md)
- [Hudson and Kaplan's $R_m$](../../hudson-kaplan-bound-on-recombination-events/rm.md)

## Proof depends on

- [Characterization of site pairs failing the four-gamete test](../../hudson-kaplan-bound-on-recombination-events/not-four-gametes-iff.md)
- [Perfect phylogeny and the four-gamete condition](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The four-gamete test, the conflict graph and its nontrivial connected components.
2. The history bound $R_s$, defined by removing uninformative columns and nonredundant rows one at a time, and the proof that $R_s \le R_{\min}$.
3. The structure of nontrivial conflict components, each forcing a separate nonredundant row removal through two conflict edges, the proof of $R_c \le R_s$, the $O(nm^2)$ algorithm and comparisons with $R_m$ and $R_h$.

## Sources

- [Bafna and Bansal, *The number of recombination events in a sample history: conflict graph and lower bounds*, IEEE/ACM Transactions on Computational Biology and Bioinformatics (2004)](https://doi.org/10.1109/TCBB.2004.23)
