# Every tensor has a finite pure-tensor sum

For a commutative semiring $R$ and any $R$-semimodules $M,N$, every $z\in M\otimes_RN$ is a sum $\sum_{j=1}^n m_j\otimes n_j$ for some $n\in\mathbb N$. The empty sum represents zero.

## Proof sketch

Apply pure/additive tensor induction to the existence of a finite list. A pure tensor has a singleton list; addition concatenates two finite lists. The zero tensor also has the empty list.

## Depends on

- [module](../../module.md)

## Proof depends on

- [Induction on pure tensors and addition](tensor-product-pure-additive-induction.md)

## Sources

- The mathlib Community, mathlib4 at the pinned revision — [source construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L136); the comparison or finite-list consequence follows from the explicit construction and proof inputs above.
