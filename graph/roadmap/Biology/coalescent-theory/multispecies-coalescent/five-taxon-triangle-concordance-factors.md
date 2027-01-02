# Quartet concordance factors for a five-taxon tree and its central triangles

Let $T$ be the unrooted binary tree with two pairs of leaves sharing a neighbour (cherries),
$a_1,a_2$ and $b_1,b_2$, and a fifth leaf $c$. Its central vertex joins the two cherry stems and
the edge to $c$. Replace this vertex by a triangle with one vertex for each of these three edges.
Write $N_a,N_b,N_c$ for the three semidirected level-1 networks so obtained: in $N_i$ the two
hybrid edges point into the vertex next to the $i$-cherry or, for $i=c$, next to $c$.

Use the network multispecies coalescent with independent inheritance and one gene lineage per taxon.
Tree edges have positive lengths and hybrid edges nonnegative lengths in coalescent units. No
ultrametricity assumption is made. An edge of length $t$ has edge probability $e^{-t}$. Let
$\ell_1,\ell_2$ be the edge probabilities of the stems
joining the $a$- and $b$-cherries, respectively, to the centre. On a triangle let $x$ be the edge
probability of its sole tree edge. At the hybrid node the two parental choices have probabilities
$\gamma,1-\gamma$, with $0<\gamma<1$.

Write $\mathrm{CF}_{ij\mid kl}$ for the probability that the gene tree on the four indicated samples
displays the unrooted split $ij\mid kl$. Put

$$
P=\mathrm{CF}_{a_1 b_1\mid a_2 c},\qquad
Q=\mathrm{CF}_{a_1 b_1\mid b_2 c},\qquad
R=\mathrm{CF}_{a_1 b_1\mid a_2 b_2}.
$$

Then

$$
(P,Q,R)=\left(\frac{\ell_1 u}{3},\frac{\ell_2 v}{3},\frac{\ell_1\ell_2 w}{3}\right)
$$

with the following coefficients:

- On $T$, $u=v=w=1$.
- On $N_c$, take $\gamma$ on the hybrid edge from the $a$ side. Then
  $u=\gamma+x-\gamma x$, $v=1-\gamma+\gamma x$ and $w=x$.
- On $N_a$, take $\gamma$ on the hybrid edge from the $b$ side. Let $h_1,h_2$ be the edge
  probabilities on the hybrid edges from the $b$ and $c$ sides, respectively. Then

    $$
    \begin{aligned}
    u&=\gamma^2 h_1+\gamma(1-\gamma)(3-x)+(1-\gamma)^2h_2,\\
    v&=\gamma+(1-\gamma)x,\\
    w&=\gamma^2 h_1+2\gamma(1-\gamma)+(1-\gamma)^2 h_2 x.
    \end{aligned}
    $$

  For $N_b$ interchange the $a$ and $b$ labels throughout the $N_a$ case, including the stem labels.

## Depends on

- [Binary networks and their semidirected forms](tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)
- [Level-1 cycles and edge probabilities](level-1-two-cycles-not-identifiable.md)
- [Gene-tree topology weights under independent inheritance](fixed-network-coalescent/network-gene-tree-weight.md)
- [Inheritance probability of a parent](../../population-structure/admixture-graph-models/admixture-graphs/inherit.md)
- [Gene trees displaying quartet splits](displays-split.md)
- [Quartet concordance factors and induced quartet networks](quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md)

## Proof depends on

- [Gene-tree topology weights under independent inheritance](fixed-network-coalescent/network-gene-tree-weight.md)
- [Root independence of quartet concordance factors](quartet-cfs-independent-of-the-root.md)
- [Quartet concordance factors on a species tree](quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md)
- [Probability that two lineages remain distinct](tavare-prob-two-two.md)

## Sources

- E. S. Allman, H. Baños, M. Garrote-Lopez and J. A. Rhodes, [*Identifiability of Level-1 Species Networks from Gene Tree Quartets*](https://pmc.ncbi.nlm.nih.gov/articles/PMC11272829/), *Bulletin of Mathematical Biology* 86 (2024), 110, §§2–3, Fig. 5, Proposition 8 (interchange of labels), Appendix B.1 (cherry notation) and Appendix B.2, Propositions 32(a), 33(a) and 34(a).
