# The factor is the block-counting transition probability

For $n \in \mathbb{N}$, lineage
counts $1 \le b \le a \le n$ and $\Delta\tau \in \mathbb{R}$, `lineageProb a b Δτ` is the entry
$(a, b)$ of $\exp(\Delta\tau\, G_n)$, where $G_n$ is the rate matrix of Kingman's
block-counting process on $\{0, \dots, n\}$ (`blockCountingGenerator`).

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (3) (Tavaré's transition probabilities of the number of lines of descent).
