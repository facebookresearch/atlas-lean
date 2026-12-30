# Arithmetical coding of finite integer sequences

One relation definable in integer arithmetic decodes every finite sequence of integers from a pair of natural numbers. It is Gödel's $\beta$ function together with a coding of integers by natural numbers.

**Setting.** Let $\mathcal N$ be the [language of first-order arithmetic interpreted in $\mathbb Z$](first-order-arithmetic-as-an-assertion-language.md). A relation $S\subseteq\mathbb Z^m$ is *arithmetical* if some formula of $\mathcal N$ with free variables among $m$ distinct variables holds exactly when the values of these variables form a tuple in $S$. For $z\in\mathbb Z$ let $\ulcorner z\urcorner$ be the natural number $2z$ if $z\ge0$ and $-2z-1$ if $z<0$. Define $D\subseteq\mathbb Z^4$ by

$$D(a,b,i,z)\iff a\ge0,\ b\ge0,\ i\ge0\ \text{ and }\ \ulcorner z\urcorner=a\bmod\bigl((i+1)b+1\bigr),$$

where $a\bmod q$ is the remainder in $\{0,\dots,q-1\}$.

**Lemma.**

1. $D$ is arithmetical.
2. For all integers $a,b,i$ there is at most one integer $z$ with $D(a,b,i,z)$.
3. For every $m\ge0$ and all integers $z_0,\dots,z_m$ there are natural numbers $a,b$ such that, for every $i\in\{0,\dots,m\}$ and every integer $z$, $D(a,b,i,z)$ holds if and only if $z=z_i$.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)

## Proof depends on

- [Decoding the arithmetic code of a finite sequence](../../../../Logic/proof-theory/recovering-a-finite-sequence-with-the-beta-funct/decoding-the-arithmetic-code-of-a-finite-sequenc.md)

## Expansion

- A formula of $\mathcal N$ for the graph of the coding $z\mapsto\ulcorner z\urcorner$, and the injectivity of this coding.
- A formula of $\mathcal N$ for the graph of the remainder $a\bmod q$ on natural numbers $a$ and $q\ge1$.
- The passage from the decoding of a list of natural numbers of length $m+1$ to integers $z_0,\dots,z_m$.

## Sources

The lemma is derived here. The references give the decoding of lists of natural numbers and the background.

- Mathlib, [`Nat.beta_unbeta_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L102 "Nat.beta_unbeta_coe"): the decoding lemma for lists of natural numbers, used in part 3.
- G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*, MIT Press, 1993, §7.2 (not read; unverified): the $\beta$ predicate in the assertion language of IMP and its extension to sequences of integers.
