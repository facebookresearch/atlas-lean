# Semiconjugacy passes to iterates

Let $g:A\to A$ and $h:B\to B$ be self-maps and let $f:A\to B$. Suppose $f(g(x))=h(f(x))$ for every $x\in A$. Then for every natural number $r$ and every $x\in A$,

$$
f(g^{[r]}(x))=h^{[r]}(f(x)).
$$

The brackets denote iteration, with the identity map at index zero.

## Sources

- Mathlib, [`Function.Semiconj.iterate_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L110-L112 "Function.Semiconj.iterate_right"). For the notation: [`Function.Semiconj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Conjugate.lean#L33-L34 "Function.Semiconj"), [`Nat.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L40-L42 "Nat.iterate").
