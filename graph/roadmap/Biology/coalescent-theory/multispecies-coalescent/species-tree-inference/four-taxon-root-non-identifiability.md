# The species-tree root is not identifiable from unrooted quartet probabilities

**Theorem (Allman, Degnan and Rhodes, §4.1, Proposition 3).** Under the multispecies coalescent with one lineage sampled per taxon, the distribution of unrooted gene-tree topologies on four taxa does not determine the root of the species tree. In fact, let $a,b,c,d$ be distinct taxa and choose lengths in coalescent units with $x>z>0$ and $y_1,y_2,y_3,y_4>0$. The five rooted binary species trees below have the same distribution. A length following a parenthesized group labels the edge from that group to its parent; pendant lengths are omitted.

$$
\begin{aligned}
&(((a,b){:}x,c){:}y_1,d), \\
&(((a,b){:}x,d){:}y_2,c), \\
&(((c,d){:}x,a){:}y_3,b), \\
&(((c,d){:}x,b){:}y_4,a), \\
&((a,b){:}z,(c,d){:}(x-z)).
\end{aligned}
$$

**Proof.** In caterpillar $i$, for $i\in\{1,2,3,4\}$, the quartet probability formula depends only on the length $x$ of the edge above its two-taxon clade, not on the length $y_i$ of the next edge. The balanced probability formula depends only on the sum of the two internal lengths, here $z+(x-z)=x$. In both formulas the split separating $\{a,b\}$ from $\{c,d\}$ has probability $1-2e^{-x}/3$, and each of the two other splits has probability $e^{-x}/3$. The five rooted topologies are distinct, so even the full distribution cannot specify which rooting produced it.

## Depends on

- [The multispecies coalescent](../gene-tree-prob.md)

## Proof depends on

- [No anomalous unrooted quartets, caterpillar species tree](../gene-tree-prob-caterpillar-split-01.md)
- [No anomalous unrooted quartets, balanced species tree](../gene-tree-prob-balanced-split-01.md)

## Sources

- E. S. Allman, J. H. Degnan and J. A. Rhodes, *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011), 833–862, §4.1, the balanced and caterpillar formulas and Proposition 3. <https://doi.org/10.1007/s00285-010-0355-7>
