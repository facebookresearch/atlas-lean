# A homogeneous right factor selects a component of the left factor

Let $A=\bigoplus_{k\in I}A_k$ be an internally graded unital semiring. For $x\in A$, denote its degree-$k$ component inside $A$ by $x_k$. Suppose the degree monoid $I$ has decidable equality and **right cancellation**: $i+j=i'+j$ implies $i=i'$. If $b\in A_j$ and $a\in A$ is arbitrary, then for every $i\in I$,

$$(ab)_{i+j}=a_i\,b.$$

The homogeneous factor remains on the right. Neither commutativity nor left cancellation is required.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DirectSum.coe_decompose_mul_add_of_right_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L132 "DirectSum.coe_decompose_mul_add_of_right_mem").
