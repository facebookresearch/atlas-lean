# Every LTL formula has an equivalent DRA

This page asks whether a deterministic Rabin automaton can check any property written as a linear temporal logic (LTL) formula. The automaton would read the infinite words on which the formula is interpreted and accept exactly the words that satisfy the formula.

A deterministic Rabin automaton (DRA) $A$ is as in [Deterministic Rabin automaton](deterministic-rabin-automaton.md). It reads infinite words $w = a_0 a_1 \cdots$ over its finite alphabet $\alpha_A$, and $L(A)$ is the set of words it accepts. Fix a finite set $AP$ of atomic propositions. LTL formulas over $AP$ are interpreted on infinite words over the alphabet $2^{AP}$, the set of all subsets of $AP$; each letter is the set of atomic propositions that hold at that position. For an LTL formula $\psi$ over $AP$ and an infinite word $w$ over $2^{AP}$, $w \models \psi$ means that $w$ satisfies $\psi$, as in [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md).

**Theorem.** Let $AP$ be a finite set of atomic propositions and consider LTL formulas over $AP$. For every LTL formula $\psi$ there is a DRA $A_\psi$ with $w \models \psi \iff w \in L(A_\psi)$ for every infinite word $w$ over $2^{AP}$; here $A_\psi$ has alphabet $\alpha_{A_\psi} = 2^{AP}$.

## Depends on

- [Deterministic Rabin automaton](deterministic-rabin-automaton.md)
- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)

## Proof depends on

None.

## Sources

- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for probabilistic systems", *Formal Methods for Eternal Networked Software Systems (SFM 2011)*, LNCS 6659, Springer, 2011, author copy <https://www.prismmodelchecker.org/papers/sfm11.pdf>, Section 7.2, discussion after Definition 21.
