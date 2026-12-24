# Restricted dyadic sequents for type inhabitation

Work in the implication and universal quantifier fragment of [intuitionistic first-order logic](../../../../Logic/first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md). There are no function symbols or equality. Terms are variables, and the signature has finitely many relation symbols, each of arity at most two. The goal is the symbol written $\bot$ by Pistone and Tranchini. We denote it by $b$ and treat it as a nullary atom.

The sequents in the inhabitation reduction have the form $\Gamma\vdash b$. Each assumption in the finite set $\Gamma$ must have one of these forms:

1. An atom other than $b$.
2. A closed formula $\forall\vec{x}.\,(P_1\to\cdots\to P_n\to Q)$, with all $P_i$ and $Q$ atomic. Every variable in $Q$ must occur in at least one $P_i$.
3. A closed formula $\forall x.\,((\forall y.\,(R(x,y)\to b))\to b)$, with $R$ binary.

Derivability uses the assumption rule and the introduction and elimination rules for $\to$ and $\forall$.

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../../../Logic/first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None. This is a definition.

## Sources

- Paolo Pistone and Luca Tranchini, [What's Decidable About (Atomic) Polymorphism?](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.27/LIPIcs.FSCD.2021.27.pdf), FSCD 2021, LIPIcs 195, §3, p. 27:6, definition of the dyadic fragment and restrictions (i)–(iii).
