# Matrix decomposition of the endomorphism algebra of a semisimple module

Let $K$ be a commutative semiring with identity and $R$ an associative unital
$K$-algebra that is a ring. Let $M$ be a finitely generated semisimple left
$R$-module, that is, a finitely generated left module isomorphic to a direct
sum of simple modules. Use the scalar action on $M$ induced by the map
$K\to R$.

There exist a nonnegative integer $r$, simple $R$-submodules
$S_1,\ldots,S_r$ of $M$, and positive integers $n_1,\ldots,n_r$ such that
there is an isomorphism of $K$-algebras

$$
\operatorname{End}_R(M)\cong\prod_{i=1}^{r} M_{n_i}(\operatorname{End}_R(S_i)).
$$

Here $\operatorname{End}_R$ denotes the algebra of $R$-linear endomorphisms
with multiplication by composition, and $M_n(D)$ denotes $n\times n$ matrices
over $D$. An empty product denotes the zero algebra.

## Sources

- J. S. Milne, *Group Theory*, version 4.01, Chapter 7, proof of Theorem 7.35,
  p. 113 (the finite-dimensional setting over a field).
- Pinned formal statement: [IsSemisimpleModule.exists_end_algEquiv_pi_matrix_end](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L145 "IsSemisimpleModule.exists_end_algEquiv_pi_matrix_end").
