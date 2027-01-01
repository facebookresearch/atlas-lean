# Arithmetic graphs of signed codes and least remainders

Use the [first-order assertion language of IMP](first-order-arithmetic-as-an-assertion-language.md) over the integers, with equality, $0,1,+,\cdot$ and $<$. A relation is *arithmetical* if a formula with free variables among its distinct argument variables defines it. Write $x\ge 0$ for $\neg(x < 0)$. All quantified variables range over the integers.

The following two formulas define the graphs of the signed code and the least nonnegative remainder, respectively:

$$
C(z,r)\iff (z\ge 0\land r=z+z)\lor(z < 0\land r+z+z+1=0),
$$

$$
E(a,q,r)\iff a\ge 0\land 0 < q\land r\ge 0\land r < q
\land\exists v\;(a=q\cdot v+r).
$$

For every integer $z$, exactly one $r$ satisfies $C(z,r)$. This value is the natural number $2z$ when $z\ge 0$ and $-2z-1$ when $z < 0$. The code is injective: if $C(z,r)$ and $C(z',r)$, then $z=z'$.

For $a\ge 0$ and $q\ge 1$, exactly one $r$ satisfies $E(a,q,r)$, namely $a\bmod q$. Outside this domain no $r$ satisfies $E(a,q,r)$.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)

## Proof depends on

None.

## Sources

The main result is derived here. The reference is for background only.

- G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*, MIT Press, 1993, §7.2 (not read; unverified): the $\beta$ predicate in the assertion language of IMP and its extension to sequences of integers.
