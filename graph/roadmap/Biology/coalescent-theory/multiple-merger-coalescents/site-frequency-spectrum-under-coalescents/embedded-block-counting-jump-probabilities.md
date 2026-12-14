# Embedded jump probabilities of the Λ-coalescent block-counting process

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Let $(Y_t)_{t\ge0}$ be the [block-counting process of the $\Lambda$-coalescent](../../coalescents/block-counting-generator.md), which counts ancestral lineages. For integers $i>j\ge1$, its jump rates are

$$
q_{ij}=\binom{i}{i-j+1}\lambda_{i,i-j+1},
$$

where $\lambda_{i,r}$ is the rate at which a specified set of $r$ among $i$ blocks merges. Write

$$
-q_{ii}=\sum_{j=1}^{i-1}q_{ij}.
$$

For $i\ge2$ and $1\le j<i$, define the transition probabilities of the embedded discrete skeleton chain by

$$
p_{ij}:=\frac{q_{ij}}{-q_{ii}}.
$$

The state $i=1$ is outside this definition.

The source identifies these as “the transition probabilities of the embedded discrete skeleton chain” (arXiv:1305.6043, display labeled def:pij).

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [A nonzero Λ gives a positive merger rate from two blocks on](total-merger-rate-pos.md)

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: the paragraph introducing the block-counting process and the display defining the embedded transition probabilities; arXiv:1305.6043, label def:pij.
