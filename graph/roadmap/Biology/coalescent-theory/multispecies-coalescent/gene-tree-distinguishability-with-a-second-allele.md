# A second allele distinguishes two networks with the same displayed trees

Consider two rooted binary species networks $N_1,N_2$ on $A,B,C,D$. Start with the rooted tree
$(A,(D,C))$ and insert a vertex $u_X$ on the pendant edge to each $X$ in $\{A,D,C\}$. Add two
hybrid nodes $H,K$ and a leaf $B$ below $K$. The table gives the parents of each hybrid, with the
probability of choosing that parent when tracing a lineage backwards.

| Network | Parents of $H$ | Parents of $K$ |
| --- | --- | --- |
| $N_1$ | $u_D$ with $2/3$, $u_C$ with $1/3$ | $u_A$ with $1/3$, $H$ with $2/3$ |
| $N_2$ | $u_A$ with $3/7$, $u_D$ with $4/7$ | $H$ with $7/9$, $u_C$ with $2/9$ |

Use coalescent units. All edges of $N_1$ have length $1$. In $N_2$ the original subdivided tree
has length $1$ on each edge. For $x=y=1/2$, the lengths on the other edges are

$$
\begin{aligned}
t(u_A,H)&=1-x, & t(u_D,H)&=2-x, & t(H,K)&=x+y,\\
t(u_C,K)&=2+y, & t(K,B)&=1-y.
\end{aligned}
$$

The networks display the same three rooted species trees, including branch lengths. Under the
network multispecies coalescent with independent parental choices, **one allele per species** gives
the same probability for every rooted, labelled gene-tree topology on the two networks.

Now sample **two alleles from $B$** and one from each of $A,C,D$, without changing either network.
Write $b_1,b_2$ for the samples from $B$ and $a,c,d$ for the others. For the rooted topology
$g=((((a,d),c),b_1),b_2)$ the probabilities satisfy

$$
\Pr_{N_1}(g)>\Pr_{N_2}(g).
$$

## Depends on

- [Rooted binary phylogenetic networks](tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)
- [Equality of displayed weighted-tree families](../../phylogenetics/phylogenetic-networks/regularization-and-normalization-of-networks/canonical-forms-of-phylogenetic-networks/indistinguishable.md)
- [Lineage process under independent inheritance](fixed-network-coalescent/lineage-process.md)
- [Rooted gene-tree topologies on alleles sampled within species](../../phylogenetics/inference-and-comparison/multispecies-network-coalescent-with-branch-lengths/gene-tree-topology-probability-on-a-network-via-mul-trees.md)

## Proof depends on

- [Gene-tree topology weights under independent inheritance](fixed-network-coalescent/network-gene-tree-weight.md)
- [The multispecies coalescent on a species tree](gene-tree-prob.md)
- [Probability that two lineages remain distinct](tavare-prob-two-two.md)
- [Probability that three lineages remain distinct](tavare-prob-three-three.md)

## Sources

- S. Zhu and J. H. Degnan, [*Displayed Trees Do Not Determine Distinguishability Under the Network Multispecies Coalescent*](https://pmc.ncbi.nlm.nih.gov/articles/PMC5837799/), *Systematic Biology* 66 (2017), 283–298, Fig. 2 and the decomposition of networks $N_1$ and $N_2$ in the section on distinguishability of networks with the same displayed trees, especially the example with $\lambda_1=\cdots=\lambda_{12}=1$ following Fig. 5.
