# Moore–Newman epidemics and percolation on small-world networks

Site percolation on the Newman–Watts small-world network, a ring with random shortcuts, has an explicit threshold: with $\phi$ shortcut edges per site and nearest-neighbour ring bonds, the mean finite cluster size diverges as the occupation probability increases to $p_c(\phi)$, above which a giant outbreak cluster exists.

Let $L$ sites lie on a ring, each joined to its two nearest neighbours, and let $\phi L$ shortcut edges, $\phi>0$, join uniformly random pairs of sites, so there are $\phi$ shortcut edges per site (one ring bond per site). Each site is independently occupied with probability $p\in(0,1)$, and an SIR outbreak from an occupied site spreads along edges between occupied sites. Consider the limit $L\to\infty$.

**Theorem (Moore and Newman, 2000).** Under the hypotheses above, the mean size of the cluster containing a random occupied site is finite for $p<p_c$ and tends to infinity as $p\uparrow p_c$, and a cluster containing a positive fraction of sites exists for $p>p_c$, where

$$
p_c=\frac{\sqrt{4\phi^2+12\phi+1}-2\phi-1}{4\phi},
$$

so $p_c\to 1$ as $\phi\to 0$ and $p_c\sim 1/(2\phi)$ as $\phi\to\infty$.

## Depends on

None.

## Proof depends on

- [Site and bond percolation on configuration-model networks](../../../../GraphTheory/social-networks/complex-network-structure-and-cascades/configuration-model-site-and-bond-percolation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Small-world ring with random shortcuts and the mapping of SIR outbreaks to site percolation clusters.
2. Generating function for local clusters along the ring and the self-consistency over shortcuts.
3. Divergence of the mean cluster size and the explicit critical occupation probability.

## Sources

- [C. Moore and M. E. J. Newman, *Epidemics and percolation in small-world networks*, Physical Review E 61 (2000), 5678-5682](https://doi.org/10.1103/PhysRevE.61.5678)
