# Split Product Sum of cluster Set eq

Let $T$ be an unrooted binary tree with $n$ labelled leaves and let $a$ be one of
them. Suppose $H$ is the set of clusters of $T$ seen from $a$: each vertex gives the
set of leaves other than $a$ whose paths from $a$ contain that vertex. Write $\Gamma(T,a)$
for the sum over internal edges of the product of the two side sizes, using the side away
from $a$ to count each split once. Then $\Gamma(T,a)$ equals the sum of $|A|(n-|A|)$ over
all clusters $A \in H$ with at least two leaves in $A$ and at least two outside it. The
empty sum is zero.
