# System F inhabitation with assumptions

An instance consists of a finite environment $\Delta = \{x_1 : A_1, \ldots, x_m : A_m\}$
with distinct term variables and a type $B$. The question is whether there is a
Church-style term $M$ with $\Delta \vdash M : B$. The environment may be empty;
the types may have free type variables. Use the named types of
[Curry-style System F](curry-style-system-f.md), but with explicit term annotations,
type abstractions and type applications, typed by the Church-style rules of
[Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)
read with named variables: type abstraction over $a$ requires $a$ not free in the
types of the environment.

For coding inputs, use this convention. Number type variable names by nonnegative
integers and write $w(i) = 1^i0$ for $i$ ones followed by a zero. In prefix order,
encode a variable $i$ by $00\,w(i)$, an arrow by $01$ followed by the codes of its
domain and codomain, and a universal type binding $i$ by $10\,w(i)$ followed by the
code of its body. A list of assumptions and a goal have code the natural number
with binary expansion

$$
1\,w(m)\,\mathrm{code}(A_1)\cdots\mathrm{code}(A_m)\,\mathrm{code}(B).
$$

The assumption positions name the term variables. Reject numbers that do not
parse exactly, including zero and codes with trailing bits.

## Depends on

- [Curry-style System F](curry-style-system-f.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)

## Proof depends on

None.

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §2, Definitions 1–5 and Problem 6, pp. 2:2–2:3, for the syntax, environments, typing and question. The binary notation is a convention of this page.
