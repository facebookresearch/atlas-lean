# PhyC branch-length null for phenotype-associated convergent mutations

Let the branches of a reconstructed phylogeny form a finite set $\mathcal B$ with branch lengths $\ell_b \ge 0$ and tree length $L = \sum_b \ell_b$, and let $\mathcal B_R \subseteq \mathcal B$ be any set of branches, such as those an ancestral reconstruction labels as leading to phenotype-positive (for example drug-resistant) isolates, with $L_R = \sum_{b \in \mathcal B_R} \ell_b$. In the null model of the **phylogenetic convergence (PhyC) test**, $n$ mutation events at a target (a nucleotide site, a gene or an intergenic region) are placed on branches $Y_1, \dots, Y_n$, measurable maps on a measurable space with a measure $\mathbb P$, mutually independent, each landing on branch $b$ with probability $\mathbb P(Y_i = b) = \ell_b / L$ ([the PhyC branch-length null](../is-branch-length-null.md)). Then the number $X = \#\{i : Y_i \in \mathcal B_R\}$ of events on resistant branches has the law

$$X \sim \mathrm{Binomial}\!\left(n,\; \frac{L_R}{L}\right),$$

where $L_R / L$ is read as $0$ when $L = 0$. Only the branch lengths and the set $\mathcal B_R$ enter; the topology of the tree does not.

## Remarks

The one-sided p-value of $x$ observed events on resistant branches is $\mathbb P(X \ge x)$, the binomial upper tail ([the PhyC p-value](../measure-real-le-hit-count.md)), which is also the probability that at least $x$ events land on resistant branches and at most $y$ on the others when $n = x + y$ ([the source's event](../measure-real-le-hit-count-and-hit-count.md)).

The source's claims beyond the statement above. "Briefly, for each TIM with mutations in x resistant branches and y sensitive branches, we redistributed the x + y hits onto the phylogeny, with branches receiving hits at random, in proportion to their length. We repeated this permutation 10,000 times to obtain an empirical P-value assessing the significance of the association of each TIM with resistance. This procedure controls for the tree topology, including the distribution of resistance phenotypes across the tree, and for local mutation rate within each TIM." (Farhat et al. 2013, description of the PhyC test.)

## Sources

- M. R. Farhat, B. J. Shapiro, K. J. Kieser, et al., "Genomic analysis identifies targets of convergent positive selection in drug-resistant *Mycobacterium tuberculosis*", Nature Genetics 45 (2013), 1183–1189, <https://doi.org/10.1038/ng.2747> (PMC3887553), Results, description of the PhyC test.
