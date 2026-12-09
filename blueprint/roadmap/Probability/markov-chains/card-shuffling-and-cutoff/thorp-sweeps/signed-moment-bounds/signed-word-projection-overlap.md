# Overlap of signed word-type projections

Let $I,J$ be finite sets with $J\ne\varnothing$, and let $W\subseteq I\times J$ be the occupied cells. Fix an integer $q\ge1$. Use the counting Hilbert space on words indexed by $W$ with $q$ even and $q$ odd colors. A type $T=(\alpha,\beta)$ of size $p$ consists of partitions of $u,v$ with $u+v=p$, both of height at most $q$. Set

$$
S(T)=\sum_{a}a\log(p/a),\qquad C_q(T)=e^{S(T)}(u+1)^{q^2}(v+1)^{q^2},
$$

summing the positive row lengths of the two partitions with multiplicity. For a type on $p$ cells, the projection $P_T$ is block diagonal by the set of $u$ positions assigned even colors. On each such allocation take the tensor product of the ordinary Specht-isotypic projections of types $\alpha$ and $\beta$ on the even and odd subwords, respectively; on every other allocation it is zero.

Choose a global type $D$ of size $|W|$, one type $H_j$ for the occupied cells in each column $j$, and one type $K_i$ for those in each row $i$, each of the corresponding size. Regroup the same cells by columns to take the product projection $P_H$, and by rows to take $P_K$. Put $m=|J|$ and $k_i=|\{j:(i,j)\in W\}|$. In the operator norm,

$$
\|P_H P_K P_D\|^2\le\min\!\left\{1,\ e^{-S(D)}\prod_{j\in J}C_q(H_j)\prod_{i\in I}C_q(K_i)\prod_{i:k_i>0}(m/k_i)^{k_i}\right\}.
$$

The global projection acts first. An empty row has missing-cell factor one.

## Proof sketch

Dominate the column and row projections separately by mixtures of positive tensor densities. The global projection contributes $e^{-S(D)}$; the cellwise product estimate on the occupied board leaves the last product over rows. The other bound, one, uses that the three operators are orthogonal projections.

## Depends on

- [The Hilbert Specht representation](../../specht-representation.md)

## Proof depends on

- [A unitary row-tabloid model for Hilbert Specht space](unitary-row-tabloid-model.md)

## Sources

- [`signed_word_type_angle`, statement and proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/SignedTypeAngle.lean#L16-L62).
- [Word and pair type projections](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/PairWordTypes.lean#L51-L89); [carrier cost and grouping by fibers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/GroupedDensity.lean#L104-L128); [missing-line and missing-cell factors](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/ProvedRanges3.lean#L451-L483).
