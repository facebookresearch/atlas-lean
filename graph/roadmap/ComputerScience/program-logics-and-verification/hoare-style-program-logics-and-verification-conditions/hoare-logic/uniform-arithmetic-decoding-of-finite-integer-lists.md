# Uniform arithmetic decoding of finite integer lists

Work in [first-order arithmetic over the integers](first-order-arithmetic-as-an-assertion-language.md) with equality, $0,1,+,\cdot$ and $<$. For an integer $z$, let $c(z)=2z$ if $z\ge 0$ and $c(z)=-2z-1$ otherwise. For nonnegative integers $a,b,i$ define

$$
D(a,b,i,z)\iff c(z)=a\bmod\bigl((i+1)b+1\bigr),
$$

where the remainder is nonnegative and strictly below the modulus. If any of $a,b,i$ is negative, $D(a,b,i,z)$ is false for every integer $z$.

One formula with free variables among $a,b,i,z$ defines $D$ in this language. For every integer triple $(a,b,i)$, at most one integer $z$ satisfies $D(a,b,i,z)$.

For every integer $m\ge 0$ and every list $z_0,\ldots,z_m$ of integers, there are natural numbers $a,b$ such that

$$
D(a,b,i,z)\iff z=z_i
\qquad(0\le i\le m,\ z\in\mathbb Z).
$$

The same pair works at all these indices, including the single index $0$ when $m=0$. Only the recovery assertion is restricted to indices of the list. Single-valuedness does not test whether an index belongs to the list.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)

## Proof depends on

- [Arithmetic graphs of signed codes and least remainders](arithmetic-graphs-of-signed-codes-and-least-remainders.md)
- [Decoding the arithmetic code of a finite sequence](../../../../Logic/proof-theory/recovering-a-finite-sequence-with-the-beta-funct/decoding-the-arithmetic-code-of-a-finite-sequenc.md)

## Sources

The main result is derived here. The references give the decoding of lists of natural numbers and the background.

- Mathlib, [`Nat.beta_unbeta_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L102 "Nat.beta_unbeta_coe"): the decoding lemma for lists of natural numbers.
- G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*, MIT Press, 1993, §7.2 (not read; unverified): the $\beta$ predicate in the assertion language of IMP and its extension to sequences of integers.
