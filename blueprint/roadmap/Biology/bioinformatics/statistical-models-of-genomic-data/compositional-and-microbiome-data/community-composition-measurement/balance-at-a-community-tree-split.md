# Balance at a community-tree split

Let a rooted binary tree index a finite collection of taxa. At an internal node let $L,R$ be its disjoint, nonempty sets of descendant leaves on the left and right, with $r=|L|$ and $s=|R|$. Given a [positive composition](../../../../../Probability/linear-models-multivariate/centred-log-ratio-transform-of-compositional-dat/pos-composition.md) $x$, put $g_U(x)=(\prod_{i\in U}x_i)^{1/|U|}$ for either group. The oriented balance at this node is

$$b_{L,R}(x)=\sqrt{\frac{rs}{r+s}}\log\frac{g_L(x)}{g_R(x)}.$$

The coordinate compares group geometric means, not the sums of the groups. Both groups must be positive on every part used in the logarithm. This definition does not prescribe a replacement for zero counts, and orthogonality of balance coordinates does not imply statistical independence.

## Remarks

A common positive rescaling of the parts cancels ([Balance smul](../balance-smul.md)); interchanging the two children negates the coordinate ([Balance swap](../balance-swap.md)).

## Expansion

Statement prerequisites:

- [Strictly positive compositions](../../../../../Probability/linear-models-multivariate/centred-log-ratio-transform-of-compositional-dat/pos-composition.md)

## Sources

- J. J. Egozcue and V. Pawlowsky-Glahn, “Groups of Parts and Their Balances in Compositional Data Analysis,” *Mathematical Geology* 37 (2005), 795–828, for the general construction of balances. [Journal article](https://doi.org/10.1007/s11004-005-7381-9).
- J. T. Morton et al., “Balance Trees Reveal Microbial Niche Differentiation,” *mSystems* 2 (2017), e00162-16, “Concept,” equation (1), and Materials and Methods, for the application of the coordinate to a microbial community and the orientation of the split. [Journal article](https://doi.org/10.1128/mSystems.00162-16).
