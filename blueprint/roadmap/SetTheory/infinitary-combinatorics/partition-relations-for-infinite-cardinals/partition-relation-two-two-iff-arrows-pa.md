# The two-colour arrow for pairs is the symmetric pair relation

Let $\kappa$ and $\mu$ be
cardinals in the lowest type universe with $2 \le \mu \le \kappa$. The [partition relation](partition-relation.md)
$\kappa \to (\mu)^2_2$, for colourings of the two-element subsets with two colours and target
$\mu$ for each colour, holds if and only if for every type $X$ in that universe of cardinality $\kappa$ and every
symmetric colouring $c$ of the ordered pairs of elements of $X$ with two colours there are a
subset $H \subseteq X$ of cardinality $\mu$ and a colour $b$ such that $c(x, y) = b$ for all
distinct $x, y \in H$ (the [partition relation for pairs with two colours](../partition-calculus/arrows-pairs.md)).
Only pairs of distinct elements affect the second relation.

## Sources

- [`MetaMathlibExt.partitionRelation_two_two_iff_arrowsPairs`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/InfinitaryCombinatorics/PartitionRelation.lean#L109).
