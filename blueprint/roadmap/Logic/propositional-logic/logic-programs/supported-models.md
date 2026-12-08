# Supported models

Let $P$ be a [finite ground normal logic program](normal-logic-program.md). A set of atoms $I$ is a *supported model* of $P$ if it is a [model of $P$](models-of-a-normal-logic-program.md) and is [supported by $P$](is-supported.md): for every $a\in I$, some rule of $P$ with head $a$ has body true in $I$.

## Expansion

Statement prerequisites:

- [Normal logic program](normal-logic-program.md)
- [Models of a normal logic program](models-of-a-normal-logic-program.md)

## Related topics

- [Supported Models self Loop](supported-models-self-loop.md): the program $p \leftarrow p$ has exactly the supported models $\emptyset$ and $\{p\}$, so supported models need not be minimal.

## Sources

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Definition 2.17 (after Apt, Blair and Walker) and Program 2.20.
- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.1 (sets of literals supported by a program, defined just before Proposition 3.3).
