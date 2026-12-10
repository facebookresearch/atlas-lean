# One-head automata accept the regular languages

This page asks which languages a multi-head finite automaton accepts when it has only one head. The question covers all four classes: two-way or one-way, and nondeterministic or deterministic.

A $k$-head finite automaton, as defined in [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md), is a finite automaton whose $k$ read-only heads move independently over the input word between two end markers. It is one-way if no head ever moves left, and deterministic if each situation allows at most one move. For $k \ge 1$, $\mathrm{2NFA}(k)$, $\mathrm{2DFA}(k)$, $\mathrm{1NFA}(k)$ and $\mathrm{1DFA}(k)$ are the classes of nondeterministic two-way, deterministic two-way, nondeterministic one-way and deterministic one-way $k$-head finite automata. $\mathscr{L}(X)$ is the family of languages accepted by automata of class $X$. $\mathrm{REG}$ is the family of regular languages, that is, the languages described by regular expressions, or equivalently accepted by ordinary finite automata.

**Theorem.** One head gives exactly the regular languages: $\mathscr{L}(\mathrm{2NFA}(1)) = \mathscr{L}(\mathrm{2DFA}(1)) = \mathscr{L}(\mathrm{1NFA}(1)) = \mathscr{L}(\mathrm{1DFA}(1)) = \mathrm{REG}$.

## Depends on

- [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, "Multi-head finite automata: characterizations, concepts and open problems", in *Complexity of Simple Programs (CSP 2008)*, Electronic Proceedings in Theoretical Computer Science 1, pp. 93–107, 2009, doi:10.4204/EPTCS.1.9; Section 2 of the version arXiv:0906.3051v1: the paragraph after the definitions (one-head machines characterize the regular languages).
