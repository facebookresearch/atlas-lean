# Polynomial decay of Schwartz maps and their derivatives

Let $E$ and $F$ be real normed spaces and let $f:E\to F$ be a Schwartz map. For each pair of nonnegative integers $k,n$ there is a real constant $C>0$ such that

$$
\|x\|^k\,\|D^n f(x)\|\le C\qquad(x\in E).
$$

Here $D^n$ is the iterated real Fréchet derivative, with its multilinear operator norm. For $n=0$ the norm is $\|f(x)\|$, and for $k=0$ the weight is one even at the origin.

Source: Mathlib, [`SchwartzMap.decay`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L95-L98 "SchwartzMap.decay").
