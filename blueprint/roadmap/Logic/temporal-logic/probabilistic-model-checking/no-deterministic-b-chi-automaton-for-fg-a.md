# No deterministic Büchi automaton for FG a

This page asks whether deterministic Büchi automata, which are simpler than deterministic Rabin automata, could represent LTL properties instead. It looks at the property that from some point on an atomic proposition always holds.

A *deterministic Büchi automaton* $B = (Q, \bar q, \alpha_B, \delta_B, F)$ has a finite set $Q$ of states, an initial state $\bar q$, a finite alphabet $\alpha_B$, a total transition function $\delta_B : Q \times \alpha_B \to Q$ and a set $F \subseteq Q$ of accepting states. Every infinite word $w = a_0 a_1 \cdots$ over $\alpha_B$ has a unique run $\bar q \xrightarrow{a_0} q_1 \xrightarrow{a_1} q_2 \cdots$. $B$ accepts $w$ if the run contains states from $F$ infinitely often, and $L(B)$ is the set of accepted words.

Fix a finite set $AP$ of atomic propositions with $a \in AP$. LTL formulas over $AP$ are interpreted on infinite words over the alphabet $2^{AP}$, the set of all subsets of $AP$; each letter is the set of atomic propositions that hold at that position. $\mathbf{F}$ is the LTL operator "eventually" and $\mathbf{G}$ is "always". So for an infinite word $w$ over $2^{AP}$, $w \models \mathbf{F}\,\mathbf{G}\, a$, satisfaction as in [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md), means that from some position on every letter of $w$ contains $a$.

**Theorem.** Let $AP$ be a finite set of atomic propositions with $a \in AP$. For representing LTL formulas over $AP$, deterministic Büchi automata do not suffice (for example for $\mathbf{F}\,\mathbf{G}\, a$): there is no deterministic Büchi automaton $B$ with alphabet $\alpha_B = 2^{AP}$ such that $w \models \mathbf{F}\,\mathbf{G}\, a \iff w \in L(B)$ for every infinite word $w$ over $2^{AP}$.

## Depends on

- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)

## Proof depends on

- [No deterministic Büchi automaton accepts "eventually always 0"](../../../TheoryOfComputation/omega-automata-and-games/b-chi-automata-for-infinitely-often-and-eventual/not-exists-da-buchi-eventually-zero.md)

## Sources

- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for probabilistic systems", *Formal Methods for Eternal Networked Software Systems (SFM 2011)*, LNCS 6659, Springer, 2011, author copy <https://www.prismmodelchecker.org/papers/sfm11.pdf>, Section 7.2, discussion after Definition 21.
