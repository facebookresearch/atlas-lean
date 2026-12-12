# Restricted sequents of dyadic intuitionistic logic

Work in the implication–universal fragment of intuitionistic first-order logic, with no function symbols and finitely many relation symbols, each of arity at most two. The sequents used in the inhabitation reduction have the form $\Gamma\vdash\bot$. Each assumption in the finite context $\Gamma$ has one of the following forms:

1. An atomic formula other than $\bot$.
2. A closed formula $\forall\vec\alpha.\,(\phi_1\to\cdots\to\phi_n\to\psi)$, where the premises $\phi_i$ and the conclusion $\psi$ are atomic and every variable in $\psi$ occurs in at least one premise.
3. A closed formula $\forall\alpha.\,((\forall\beta.\,(p(\alpha,\beta)\to\bot))\to\bot)$ for a binary relation symbol $p$.

Arrows associate to the right. In the third form the implication with conclusion $\bot$ is **outside** the quantifier on $\beta$.

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../../../../Logic/first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §3, p. 27:6, conditions (i)–(iii).
