# The tensor object of two semimodules

Let $R$ be a commutative semiring and $M,N$ left $R$-semimodules. Their tensor object in the category of $R$-semimodules is the tensor product $M\otimes_R N$ with its $R$-semimodule structure. Its generating tensors $m\otimes n$ are additive in both entries, are zero when either entry is zero, and satisfy $(r m)\otimes n=r(m\otimes n)=m\otimes(r n)$. Addition adds finite sums of these generators and the zero is the empty sum.

Source: Mathlib, [`SemimoduleCat.MonoidalCategory.tensorObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Monoidal/Basic.lean#L53 "SemimoduleCat.MonoidalCategory.tensorObj").
