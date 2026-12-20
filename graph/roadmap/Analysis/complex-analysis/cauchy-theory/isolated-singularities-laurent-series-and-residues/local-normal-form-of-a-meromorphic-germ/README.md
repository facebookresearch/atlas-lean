# Local normal form of a meromorphic germ

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space and $f:K\to E$. The function is in meromorphic normal form at $x$ if it vanishes on a neighbourhood of $x$, or if on a neighbourhood of $x$ it equals $(z-x)^n g(z)$ for some integer $n$ and some $g:K\to E$ analytic at $x$ with $g(x)\ne0$. Here $x\in K$, the displayed product is scalar multiplication in $E$, and the neighbourhood includes $x$. Integer powers use $0^{-1}=0$ and $0^0=1$.

## Idea

Changing only the value at the centre does not affect meromorphy on a punctured neighbourhood. It can destroy this stronger normal form, which fixes that value as well.

## Statements

- [A power times a nonvanishing factor](a-power-times-a-nonvanishing-factor.md) (`MeromorphicNFAt`)

## In Mathlib

- [Complex tangent has meromorphic normal form at every point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Meromorphic.lean#L25 "Complex.meromorphicNFOn_tan") (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Meromorphic`, `Complex.meromorphicNFOn_tan`)
