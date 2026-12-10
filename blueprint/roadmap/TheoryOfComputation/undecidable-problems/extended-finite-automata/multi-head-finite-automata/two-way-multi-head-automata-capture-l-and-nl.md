# Two-way multi-head automata capture L and NL

This page relates two-way multi-head finite automata with any number of heads to logarithmic-space computation. It covers deterministic automata and deterministic space, and nondeterministic automata and nondeterministic space.

A $k$-head finite automaton, as defined in [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md), is a finite automaton whose $k$ read-only heads move independently over the input word between two end markers. It is deterministic if each situation allows at most one move. For $k \ge 1$, $\mathrm{2NFA}(k)$ and $\mathrm{2DFA}(k)$ are the classes of nondeterministic and deterministic two-way $k$-head finite automata. $\mathscr{L}(X)$ is the family of languages accepted by automata of class $X$. For $X$ one of $\mathrm{2DFA}$ or $\mathrm{2NFA}$, $\bigcup_{k \ge 1} \mathscr{L}(X(k))$ is the union of the families $\mathscr{L}(X(1)), \mathscr{L}(X(2)), \dots$ over all numbers of heads $k \ge 1$. It is the family of languages accepted by some automaton of class $X(k)$ for some $k$. $\mathsf{L} = \mathsf{DSPACE}(\log n)$ is the class of languages decided by deterministic Turing machines that use work space $O(\log n)$ on inputs of length $n$. $\mathsf{NL} = \mathsf{NSPACE}(\log n)$ is the same class for nondeterministic Turing machines.

**Theorem.** As Hartmanis showed, two-way multi-head automata characterize logarithmic space: $\mathsf{L} = \bigcup_{k \ge 1} \mathscr{L}(\mathrm{2DFA}(k))$ and $\mathsf{NL} = \bigcup_{k \ge 1} \mathscr{L}(\mathrm{2NFA}(k))$.

## Depends on

- [Definition of multi-head finite automata](definition-of-multi-head-finite-automata.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, "Multi-head finite automata: characterizations, concepts and open problems", in *Complexity of Simple Programs (CSP 2008)*, Electronic Proceedings in Theoretical Computer Science 1, pp. 93–107, 2009, doi:10.4204/EPTCS.1.9; Section 2 of the version arXiv:0906.3051v1: Theorem 3 (Hartmanis).
