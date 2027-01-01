# Recovering an inheritance probability on a five-taxon triangle with one known stem

Fix the [semidirected network $N_c$](five-taxon-triangle-concordance-factors.md) with a single
triangle. Two vertices connect by stems to the cherries $a_1,a_2$ and $b_1,b_2$; the third is the
hybrid vertex with sole descendant $c$. The inheritance probability on the hybrid edge from the
$a$ side is $\gamma\in(0,1)$ and that from the $b$ side is $1-\gamma$. Tree edges have positive
lengths and hybrid edges nonnegative lengths in coalescent units.

Under the network multispecies coalescent with independent inheritance, sample one gene lineage per
taxon. Let $P,Q,R$ be the [three quartet split probabilities](five-taxon-triangle-concordance-factors.md)
for $a_1b_1\mid a_2c$, $a_1b_1\mid b_2c$ and $a_1b_1\mid a_2b_2$, respectively. Suppose the stem
of the $a$-cherry has **known** edge probability $\ell_1=e^{-t_1}$, where $t_1$ is its length.
Then the quartet concordance factors together with $\ell_1$ determine the inheritance probability by

$$
\gamma=\frac{3\ell_1 QP-\ell_1 R}{\ell_1^2 Q-2\ell_1 R+3RP}.
$$

## Depends on

- [The five-taxon network with a singleton below the hybrid vertex](five-taxon-triangle-concordance-factors.md)
- [Level-1 cycles and edge probabilities](level-1-two-cycles-not-identifiable.md)
- [Gene-tree topology weights under independent inheritance](fixed-network-coalescent/network-gene-tree-weight.md)
- [Inheritance probability of a parent](../../population-structure/admixture-graph-models/admixture-graphs/inherit.md)
- [Quartet concordance factors](quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md)

## Proof depends on

- [Quartet concordance factors for a five-taxon tree and its central triangles](five-taxon-triangle-concordance-factors.md)

## Sources

- E. S. Allman, H. Baños, M. Garrote-Lopez and J. A. Rhodes, [*Identifiability of Level-1 Species Networks from Gene Tree Quartets*](https://pmc.ncbi.nlm.nih.gov/articles/PMC11272829/), *Bulletin of Mathematical Biology* 86 (2024), 110, §§2–3, Fig. 5 (centre), Appendix B.1 and Proposition 33(a),(c) in Appendix B.2, formula for $\gamma$ given $\ell_1$.
