# The linear Hahn embedding of an ordered module

Let $K$ be an Archimedean division ring with a translation-invariant linear order, $0\le 1$, and order-preserving multiplication on either side by nonnegative elements. Let $M$ be a $K$-module with a translation-invariant linear order on its additive abelian group. Its scalar action is ordered: each nonnegative scalar acts monotonically on $M$, and for each nonnegative $a\in M$ the map $k\mapsto k\mathbin{\bullet}a$ is monotone. In particular, $0\le k$ and $0\le a$ imply $0\le k\mathbin{\bullet}a$. Let the coefficient module $R$ be a $K$-module whose additive group is Archimedean with a translation-invariant linear order; no order compatibility of its scalar action is required. Write $[x]$ for the Archimedean class of $x\in M$: $[x]\le[y]$ means that $|y|\le n|x|$ for some natural number $n$. For each class $c\ne\top$ of a nonzero element, the open ball consists of zero and those nonzero $x$ with $[x]>c$; the closed ball consists of zero and those with $[x]\ge c$. Suppose there is a seed: for every such $c$, a complementary submodule to the open ball in the closed ball and a strictly increasing $K$-linear map from that complement to $R$. Then there is a strictly increasing $K$-linear map from $M$ into the lexicographically ordered Hahn series with coefficients in $R$, indexed by the classes $c\ne\top$. These series have well-ordered support. For each nonzero $a\in M$ the least exponent of its image is $[a]$; the zero series has order $\top=[0]$.

## Idea

The seed records a coefficient map at each scale. In the resulting series the first nonzero coefficient distinguishes the leading scale, while later coefficients retain information lost by looking only at its Archimedean class.

## Statements

- [The linear Hahn embedding of an ordered module](statement.md) (`hahnEmbedding_isOrderedModule`)
