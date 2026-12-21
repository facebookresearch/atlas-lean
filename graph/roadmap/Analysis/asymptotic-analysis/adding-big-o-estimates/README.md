# Adding big O estimates

Along any filter $L$, let $f_1,f_2$ take values in a seminormed additive commutative group and let $g$ have normed values. If $f_1=O_L(g)$ and $f_2=O_L(g)$, then $x↦f_1(x)+f_2(x)$ is $O_L(g)$. Here $L$ is a filter on the common domain, and $u=O_L(v)$ means that for some real constant $C≥0$, $‖u(x)‖≤C‖v(x)‖$ eventually along $L$.

## Idea

Two eventual bounds hold simultaneously on their intersection. The triangle inequality combines their constants by addition.

## Statements

- [A common order bound survives addition](a-common-order-bound-survives-addition.md) (`Asymptotics.IsBigO.add`)

## In Mathlib

- [`Asymptotics.IsBigO.const_mul_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/Ring.lean#L46 "Asymptotics.IsBigO.const_mul_left") — scaling a bounded term on the left in a normed ring (`Analysis/Asymptotics/Ring`).
