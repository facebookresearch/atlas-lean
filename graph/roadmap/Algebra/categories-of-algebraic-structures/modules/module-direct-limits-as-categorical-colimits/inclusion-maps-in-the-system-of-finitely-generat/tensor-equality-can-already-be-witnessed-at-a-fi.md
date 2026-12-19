# Tensor equality can already be witnessed at a finitely generated stage

Let $M,P$ be semimodules over a commutative semiring $R$, let $N\subseteq P$ be a finitely generated submodule, and let $x,y\in N\otimes_R M$. If their images in $P\otimes_R M$ under inclusion on the first factor agree, then there is a finitely generated submodule $N'$ of $P$ containing $N$ such that their images in $N'\otimes_R M$ already agree. No injectivity of the tensor map is assumed.

Source: Mathlib, [`Submodule.FG.exists_rTensor_fg_inclusion_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/TensorProduct.lean#L29 "Submodule.FG.exists_rTensor_fg_inclusion_eq").
