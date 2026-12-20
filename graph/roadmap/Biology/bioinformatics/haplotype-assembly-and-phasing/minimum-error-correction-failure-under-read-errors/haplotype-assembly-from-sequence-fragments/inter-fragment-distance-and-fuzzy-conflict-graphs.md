# Inter-fragment distance and fuzzy conflict graphs

Let $X$ be an $m\times n$ matrix of fragments (rows) and SNP sites (columns), with
entries $0$, $1$, or a missing call. A fragment [covers a site](covered.md) if its
entry there is observed.

The rational [site score](otimes.md) is $0$ for equal observed alleles, $1$ for
unequal observed alleles, and $1/2$ when either call is missing, including when
both are missing. The [fragment distance](frag-dist.md) averages this score over
the sites covered by either fragment. Sites missing from both are excluded. If
neither fragment covers any site, this distance is $0$.

The fuzzy graph is complete on the fragments, with one edge per unordered pair
of distinct fragments and the distance as its weight. The [cut weight](cut-weight.md)
sums the weights of edges joining opposite sides of a Boolean assignment; the
[total weight](total-weight.md) sums all edge weights. In the unweighted
[fragment conflict graph](../../haplotype-assembly-from-sequence-fragments/conflict-graph.md),
adjacency instead means [a mismatch at some jointly covered site](../../haplotype-assembly-from-sequence-fragments/fragment-conflict.md).

When **each fragment covers at least one site**, the
[range, pivot and random-cut bounds](frag-dist-range-pivot-random-cut.md) say
that all distances are in $[0,1]$, and that disjointly covered fragments have
distance $1/2$. The average weight over all $2^m$ Boolean assignments is half
the total weight, and every cut weighs at most the total weight. Thus this
average is at least half the maximum cut weight.

## Remarks

The source's claims beyond the statement above.

- “We assign 0.5 distance if the SNP is only covered by one of the two fragments
  to neutralize the contribution of the missing element. If the SNP is not
  covered by either fragment, 0 distance is cumulated at this site.” (§2.2,
  after Eq. (2).) In Eq. (1), the zero score is for all equal calls, including
  two missing calls. Definition 1 does not give a value when its denominator
  is zero.
- “When distance between the two fragments is 0.5, the two fragments alone do
  not provide sufficient information as how they need to be partitioned.”
  (§2.2, before Definition 2.) “A pair of fragments with an inter-fragment
  distance greater than $\lambda$ is more likely to be placed in different
  partitions, although the final partitioning assignment is made after all
  pairs of fragments are examined through a partitioning algorithm.”
  (§2.2, after Definition 2.)
- “Our fuzzy conflict graph assigns weights of 1, 0.33 and 0.66 to these edges,
  respectively, to lead the partitioning algorithm to group $f_1$ and $f_{10}$
  together.” (§2.3, Figure 1 example: the edges are $f_1$–$f_8$, $f_1$–$f_{10}$,
  and $f_8$–$f_{10}$, respectively.) “The problem of dividing the fragments into
  two most dissimilar groups is essentially a max-cut problem (Ausiello, 1999).”
  (§2.3, after the example.)
- “While the fragment partitioning phase aims to group rows of the variant
  matrix into two partitions, $C_1$ and $C_2$, fragment merging is intended to
  combine the fragments residing in each partition, through a SNP-wise consensus
  process, and form two haplotypes $h_1$ and $h_2$ associated with $C_1$ and $C_2$,
  respectively.” (§2.1, after Algorithm 1.) “Our focus in this article is on
  minimizing the MEC objective function. As mentioned previously, this problem
  is proved to be NP-hard (Cilibrasi et al., 2005).” (Same paragraph.)
- “The max-cut problem, however, is known to be NP-hard even when all edge
  weights are set to one (Garey and Johnson, 1990).” (§2.4, opening paragraph.)
  The random-cut bound above is about cut weight, not minimum error correction.
- “First, the algorithm eliminates all edges with pivot weights from the fuzzy
  conflict graph $G$.” “An initial partition is formed by placing the two
  fragments with largest inter-fragment distance (associated with the heaviest
  edge in $G$) into two separate partition sets $C_1$ and $C_2$.” “In the next
  phase, the algorithm alternates between the heaviest and lightest edges and
  assigns adjacent vertices (associated with fragments in $X$) to the existing
  partition if either of the vertices is already assigned to the partition.”
  (§2.4, prose following Algorithm 2.) For refinement, Algorithm 1, Phase (II),
  says “while (MEC score improves) do”, “Find fragment $\hat f$ with highest
  MEC value”, and “Assign $\hat f$ to the opposite partition”.

## Sources

- S. Mazrouee and W. Wang, “FastHap: fast and accurate single individual haplotype reconstruction using fuzzy conflict graphs”, *Bioinformatics* 30(17) (2014), i371–i378, <https://doi.org/10.1093/bioinformatics/btu442>, [PMC4147895](https://pmc.ncbi.nlm.nih.gov/articles/PMC4147895/), §§2.1–2.4, Eqs. (1)–(3), Definitions 1–3, Figure 1, and Algorithms 1–2.
