# Power-law bounds along unbounded sizes

Let $S$ be an unbounded set of positive integers, let $f:S\to\mathbb R$, and let $a,b\in\mathbb R$ with $a<b$. Suppose there is a constant $c>0$ such that $f(n)\ge c n^b$ for every $n\in S$, where the powers use $n$ as a positive real number. Then for every $C>0$ and every $N\in\mathbb N$, there is an $n\in S$ with $n\ge N$ and $f(n)>C n^a$.

In particular, no single constant $C>0$ gives an eventual upper bound $f(n)\le C n^a$ on $S$.

## Expansion

Statement prerequisites:

- [Real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

Proof prerequisites:

- [Real powers of positive bases are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-pos-of-pos.md)

## Remarks

Because $b-a>0$, $x^{b-a}$ tends to infinity as $x$ tends to infinity. Since $S$ is unbounded, choose an $n\in S$ with $n\ge N$ and $n^{b-a}>C/c$. The positive factor $n^a$ satisfies $n^{b-a}=n^b/n^a$, so $f(n)\ge c n^b>C n^a$.

## Sources

- The mathlib Community, [*mathlib4*, `tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39), for the growth of a positive power.
- The mathlib Community, [*mathlib4*, `Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263), for the quotient of two powers with the same positive base.
