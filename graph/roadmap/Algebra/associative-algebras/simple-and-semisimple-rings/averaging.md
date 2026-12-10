# Maschke averaging preserves a retraction

Let $k$ be a commutative ring with identity, $G$ a finite group, and suppose
$|G|\,1_k$ is a unit in $k$. Let $V,W$ be left $k[G]$-modules, with the scalar action
of $k$ given by restriction. Suppose $i:V\to W$ is $k[G]$-linear and $p:W\to V$ is
$k$-linear with $p(i(v))=v$ for every $v\in V$. Define the averaged map by

$$
P(w)=(|G|\,1_k)^{-1}\sum_{g\in G}g^{-1}\cdot p(g\cdot w).
$$

Then $P:W\to V$ is a $k[G]$-linear retraction of $i$: $P(i(v))=v$ for every $v\in V$.

## Sources

- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, PDF of February 14, 2021, §1.4, proof of Maschke’s theorem, p. 3 (field coefficients).
- P. Etingof et al., [*Introduction to representation theory*](https://arxiv.org/abs/0901.0827v5), arXiv:0901.0827v5, proof of Theorem 3.1(i), p. 33, averaging a projection onto a subrepresentation.
- Pinned formal statement: [LinearMap.equivariantProjection_condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L121 "LinearMap.equivariantProjection_condition").
- The averaged map and its formula: [LinearMap.equivariantProjection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L113 "LinearMap.equivariantProjection") and [LinearMap.equivariantProjection_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L116 "LinearMap.equivariantProjection_apply").
