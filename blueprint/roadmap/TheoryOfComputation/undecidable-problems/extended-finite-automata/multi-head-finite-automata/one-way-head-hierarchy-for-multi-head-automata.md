# One-way head hierarchy for multi-head automata

This page asks whether one more head adds power to one-way multi-head finite automata. The question is asked for both deterministic and nondeterministic automata.

A $k$-head finite automaton, as defined in [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md), is a finite automaton whose $k$ read-only heads move independently over the input word between two end markers. It is one-way if no head ever moves left, and deterministic if each situation allows at most one move. For $k \ge 1$, $\mathrm{1NFA}(k)$ and $\mathrm{1DFA}(k)$ are the classes of nondeterministic and deterministic one-way $k$-head finite automata. $\mathscr{L}(X)$ is the family of languages accepted by automata of class $X$. $\subset$ denotes strict inclusion.

**Theorem.** In the one-way case $k + 1$ heads accept strictly more than $k$ heads, both deterministically and nondeterministically (Yao and Rivest): for every $k \ge 1$, $\mathscr{L}(\mathrm{1DFA}(k)) \subset \mathscr{L}(\mathrm{1DFA}(k+1))$ and $\mathscr{L}(\mathrm{1NFA}(k)) \subset \mathscr{L}(\mathrm{1NFA}(k+1))$.

## Depends on

- [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, "Multi-head finite automata: characterizations, concepts and open problems", in *Complexity of Simple Programs (CSP 2008)*, Electronic Proceedings in Theoretical Computer Science 1, pp. 93–107, 2009, doi:10.4204/EPTCS.1.9; Section 2 of the version arXiv:0906.3051v1: Theorem 2 (the head hierarchy).
