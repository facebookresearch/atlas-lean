# The tensor object of two semimodules

Let $R$ be a commutative semiring and $M,N$ left $R$-semimodules. Their tensor object in the category of $R$-semimodules is the tensor product $M\otimes_R N$ with its $R$-semimodule structure. Its generating tensors $m\otimes n$ are additive in both entries, are zero when either entry is zero, and satisfy $(r m)\otimes n=r(m\otimes n)=m\otimes(r n)$. Addition adds finite sums of these generators and the zero is the empty sum.

## Idea

A bilinear rule on two inputs can be evaluated on a sum of symbols by first evaluating each pure tensor and then adding. The balancing relation ensures that putting a scalar on the left input or on the right gives the same answer. This is the feature a Cartesian product would not encode.

Source: Mathlib, [`SemimoduleCat.MonoidalCategory.tensorObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Monoidal/Basic.lean#L53 "SemimoduleCat.MonoidalCategory.tensorObj").

## Statements

- [The tensor object of two semimodules](statement.md)
- [The tensor swap for semimodules](the-tensor-swap-for-semimodules.md) — This exchanges the two inputs of the tensor object.
- [Tensor–Hom currying in the module category](tensor-hom-currying-in-the-module-category.md) — This describes maps out of the tensor object by successively fixing the input variables.
- [The tensor comparison for extension of scalars](the-tensor-comparison-for-extension-of-scalars.md) — This identifies the tensor map obtained after changing the coefficient ring.
