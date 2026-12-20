# The free module presheaf adjunction — definition

Let $R$ be a ring presheaf on a category $C$. Use the same universe $u$ for ring carriers, sets of sections and module carriers. The free module presheaf functor $L$ is left adjoint to the underlying-set presheaf functor $U$: for a presheaf of sets $P$ and an $R$-module presheaf $M$, maps $L(P)\to M$ correspond naturally to maps $P\to U(M)$. At each object $V$ of $C$, $L(P)(V)$ is the free $R(V)$-module on $P(V)$.

Source: Mathlib, [`PresheafOfModules.freeAdjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Presheaf/Free.lean#L102 "PresheafOfModules.freeAdjunction").
