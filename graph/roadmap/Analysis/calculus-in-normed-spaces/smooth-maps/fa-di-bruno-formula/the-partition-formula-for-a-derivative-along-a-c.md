# The partition formula for a derivative along a curve

Let $K$ be a nontrivially normed field and $E,F$ normed $K$-spaces. Suppose $f:K→E$ is $C^n$ at $x$ and $g:E→F$ is $C^n$ at $f(x)$. For each natural $i≤n$, the $i$th derivative of $g∘f$ at $x$ is a sum over partitions of the $i$ differentiation positions. For blocks $B_1,…,B_r$ ordered by increasing largest position, the term is $D^rg(f(x))[f^{(|B_1|)}(x),…,f^{(|B_r|)}(x)]$, with $D^r$ the iterated Fréchet derivative.

Source: Mathlib, [`iteratedDeriv_vcomp_eq_sum_orderedFinpartition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/FaaDiBruno.lean#L55 "iteratedDeriv_vcomp_eq_sum_orderedFinpartition").
