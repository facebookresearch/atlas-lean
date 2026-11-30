# Tensor products with a central simple algebra are simple

Let $k$ be a field, $A$ a central simple $k$-algebra (a simple ring with center $k$), and $B$ a simple $k$-algebra. Then
$A \otimes_k B$ is a simple ring. In particular, for every field $L$ containing $k$, not necessarily of finite degree,
$A \otimes_k L$ is a simple ring.

Proof. Let $(e_i)$ be a basis of $B$ over $k$, so that every element of $A \otimes_k B$ is uniquely $\sum_i a_i \otimes e_i$.
In a nonzero two-sided ideal $I$, choose a nonzero element whose set of indices $i$ with $a_i \neq 0$ is minimal. Multiplying
on both sides by elements of $A \otimes 1$ and using that $A$ is simple, it may be taken with some $a_{i_0} = 1$. For every
$a \in A$, the commutator with $a \otimes 1$ lies in $I$ and has fewer nonzero coefficients, so it vanishes: every $a_i$ is
central, hence lies in $k$, and the element is $1 \otimes b$ for a nonzero $b \in B$. The ideal of $B$ formed by such $b$ is
nonzero, hence all of $B$, so $1 \in I$.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter IV, Proposition 2.5 (primordial elements), Proposition 2.6
  ("The tensor product of two simple k-algebras, at least one of which is central, is again simple") and Lemma 2.7,
  pp. 127–128, and Proposition 2.15 and its proof, p. 131.
