# Bilinear forms invariant under a Lie ring action

Let $R$ be a commutative ring, $M$ an $R$-module, and $L$ a Lie ring acting on the additive group of $M$. Write $D_x(v)=[x,v]$ for the action of $x\in L$ on $v\in M$. The action is additive in both $x$ and $v$, and $D_{[x,y]}=D_x\circ D_y-D_y\circ D_x$ for all $x,y\in L$. An $R$-bilinear form $B:M\times M\to R$ is invariant if $B(D_xv,w)=-B(v,D_xw)$ for all $x\in L$ and $v,w\in M$. The operators $D_x$ need not be $R$-linear, and $B$ need not be symmetric or nondegenerate.

Source: Mathlib, [`LinearMap.BilinForm.lieInvariant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/InvariantForm.lean#L54 "LinearMap.BilinForm.lieInvariant").
