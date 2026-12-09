# DRAs capture exactly omega-regular properties

This page compares the expressive power of deterministic Rabin automata with the class of ω-regular properties of infinite words. The question is which sets of infinite words such an automaton can accept.

A deterministic Rabin automaton (DRA) $A$ is as in [Deterministic Rabin automaton](deterministic-rabin-automaton.md), and $L(A)$ is the set of infinite words it accepts. A property, meaning a set $P$ of infinite words over a finite alphabet, is $\omega$-*regular* if some (nondeterministic) Büchi automaton accepts exactly the words in $P$.

**Theorem.** DRAs capture exactly the $\omega$-regular properties: a set $P$ of infinite words over a finite alphabet is $\omega$-regular if and only if $P = L(A)$ for some DRA $A$.

## Depends on

- [Deterministic Rabin automaton](deterministic-rabin-automaton.md)

## Proof depends on

None.

## Sources

- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for probabilistic systems", *Formal Methods for Eternal Networked Software Systems (SFM 2011)*, LNCS 6659, Springer, 2011, author copy <https://www.prismmodelchecker.org/papers/sfm11.pdf>, Section 7.2, discussion after Definition 21.
