# Bilinear forms invariant under a Lie ring action

Let $R$ be a commutative ring, $M$ an $R$-module, and $L$ a Lie ring acting on the additive group of $M$. Write $D_x(v)=[x,v]$ for the action of $x\in L$ on $v\in M$. The action is additive in both $x$ and $v$, and $D_{[x,y]}=D_x\circ D_y-D_y\circ D_x$ for all $x,y\in L$. An $R$-bilinear form $B:M\times M\to R$ is invariant if $B(D_xv,w)=-B(v,D_xw)$ for all $x\in L$ and $v,w\in M$. The operators $D_x$ need not be $R$-linear, and $B$ need not be symmetric or nondegenerate.

## Idea

On $\mathbb R^2$, let $D(a,b)=(-b,a)$ be a quarter turn. Take the abelian Lie ring of integer multiples of $D$, acting by these operators. For the dot product $B$ and vectors $v=(a,b)$, $w=(c,d)$, we get $B(Dv,w)=-bc+ad$ and $B(v,Dw)=-ad+bc$. The terms cancel, so the dot product is invariant under $D$ and all its integer multiples.

Source: Mathlib, [`LinearMap.BilinForm.lieInvariant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/InvariantForm.lean#L54 "LinearMap.BilinForm.lieInvariant").

## Statements

- [Bilinear forms invariant under a Lie ring action](statement.md)
