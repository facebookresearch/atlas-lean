# State and transition kernel of the Wiuf–Hein algorithm

Take $n\ge 1$ labelled samples at time $0$ and a chromosome $[0,1)$. Measure time backwards, with coalescence rate $1$ per unordered pair. Use the homogeneous recombination convention $\rho/2$ per unit of branch time per unit of chromosome length, where $\rho\ge 0$.

**State.** At position $0\le x<1$ the state is $(x,G)$, where $G$ is the entire graph built for the prefix $[0,x]$, including branches outside the current local tree. It records the samples, the times and connections of all pairwise mergers and binary splits, and, at each split, the breakpoint and the order of the two parents (left and right). Let $L(G)$ be the sum of the time lengths of all branches up to the root, counting each branch once. Start at $x=0$ with a Kingman tree: from $n$ singletons, each pair of extant lineages merges at rate $1$ until one remains.

**Transition.** For $0\le x<1$, the kernel at $(x,G)$ is the law of the next state under the following draws, using fresh randomness at each step.

1. Draw a distance $D$ exponentially with rate $\rho L(G)/2$, taking $D=+\infty$ if the rate is zero. If $x+D\ge 1$, return the terminal state $(1,G)$ without adding an event.
2. Otherwise put $b=x+D$. Choose a point uniformly by branch length on all of $G$, independently of the distance. Insert a split there with breakpoint $b$. The old continuation is the left parent. Start a new lineage at the split for the right parent.
3. Run the new lineage backwards from the split. At each time, every extant line of $G$ is a possible target for attachment at rate $1$, including the old continuation while it is extant. Above the root there is a single target, the continuation of the root lineage. At the first attachment insert a merger. If the attachment is above the root, extend the old root lineage up to that merger, which becomes the new root.
4. Return $(b,G')$, where $G'$ retains the old graph with the split, the new branch and the merger inserted. Do not prune branches when forming the next state, even if the local tree has not changed.

**Local tree.** For a covered locus $z$, trace the samples back through the graph. At a split with breakpoint $a$, follow the left parent if $z<a$ and the right parent if $z\ge a$. Stop at the first common ancestor of all the samples at $z$. Keep the sample labels and the times of the local mergers, suppressing vertices with only one child in this tree, not in the carried graph.

## Depends on

- [Rate matrix of Kingman's partition-valued coalescent](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Genome ARGs: interval-annotated inheritance graphs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)

## Proof depends on

None.

## Sources

- P. Marjoram and J. D. Wall, *Fast "coalescent" simulation*, BMC Genetics 7 (2006), article 16, [PMC1458357](https://pmc.ncbi.nlm.nih.gov/articles/PMC1458357/), paragraph preceding Fig. 2 and Implementation, Wiuf–Hein algorithm, steps 1–5 (initial tree, exponential distance, uniform location, attachment and graph update).
- P. Fournier and F. Larribe, *Human ancestries simulation and inference: a review of ancestral recombination graph-based approaches*, Frontiers in Bioinformatics 6 (2026), 1878981, [PMC13559533](https://pmc.ncbi.nlm.nih.gov/articles/PMC13559533/), §2.2.1, discussion following Fig. 1 (Poisson process on the complete graph in the Wiuf–Hein construction).
- Y. Wong, A. Ignatieva, J. Koskela, G. Gorjanc, A. W. Wohns and J. Kelleher, *A general and efficient representation of ancestral recombination graphs*, Genetics 228 (2024), iyae100, [PMC11373519](https://pmc.ncbi.nlm.nih.gov/articles/PMC11373519/), paragraphs preceding Figs. 2 and 3 (ordered parents and half-open intervals), Fig. 2 and Appendix E (conventional local trees), and Appendix B (pairwise merger rates).
