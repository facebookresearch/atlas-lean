# Junction-sharing graph

Let $\mathcal{I}$ be a set of introns, each given by the pair $(a, b)$ of its donor end $a$ and its acceptor end $b$. The *junction-sharing graph* of $\mathcal{I}$ is the simple graph with vertex set $\mathcal{I}$ in which two distinct introns $(a, b)$ and $(a', b')$ are adjacent when $a = a'$ or $b = b'$.

An intron whose donor equals the acceptor of another is not adjacent to it for that reason. The definition takes any set of pairs of sites and does not ask for $a < b$.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).
