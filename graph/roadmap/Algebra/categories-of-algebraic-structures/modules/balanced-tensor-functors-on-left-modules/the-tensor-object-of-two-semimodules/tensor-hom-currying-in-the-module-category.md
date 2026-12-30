# Tensor–Hom currying in the module category

Let $R$ be a commutative ring and $M,N,P$ left $R$-modules, all in a common universe. There is a bijection between linear maps $M\otimes_R N\to P$ and linear maps $N\to\operatorname{Hom}_R(M,P)$. It sends $f$ to $n\mapsto(m\mapsto f(m\otimes n))$. The inverse sends $h$ to the linear map whose value on $m\otimes n$ is $h(n)(m)$.

Source: Mathlib, [`ModuleCat.monoidalClosedHomEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Monoidal/Closed.lean#L32 "ModuleCat.monoidalClosedHomEquiv").
