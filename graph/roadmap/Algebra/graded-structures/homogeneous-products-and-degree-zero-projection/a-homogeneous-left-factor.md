# A homogeneous left factor selects a component of the right factor

Let $A=\bigoplus_{k\in I}A_k$ be an internally graded unital semiring; write $x_k$ for the degree-$k$ component of $x$, viewed in $A$. Suppose the degree monoid $I$ has decidable equality and **left cancellation**: $i+j=i+j'$ implies $j=j'$. If $a\in A_i$ and $b\in A$ is arbitrary, then for every $j\in I$,

$$(ab)_{i+j}=a\,b_j.$$

No commutativity of multiplication or of the degree monoid is assumed, and the right factor need not be homogeneous.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DirectSum.coe_decompose_mul_add_of_left_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L127 "DirectSum.coe_decompose_mul_add_of_left_mem").
