# Mutual default negation has exactly two stable models

Over $\{p,q\}$, the program consisting of $p\leftarrow\mathit{not}\ q$ and $q\leftarrow\mathit{not}\ p$ has exactly the stable models $\{p\}$ and $\{q\}$. Each singleton yields the positive fact for that same atom and no other rule. For the empty and full candidates the reduct instead has least model $\{p,q\}$ and $\varnothing$, respectively.

## Depends on

- [Stable model of a normal logic program](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/is-stable-model.md)

## Proof depends on

- [Gelfond–Lifschitz reduct and least model test](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/reduct.md)

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.1 (Proposition 3.1 and its Corollary: a program has no answer set, or only the inconsistent one, or consistent answer sets only) and Section 3.8 (normal programs without answer sets).
- M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming", in *Logic Programming: Proceedings of the Fifth International Conference and Symposium*, MIT Press, 1988, pp. 1070–1080, <https://www.cs.utexas.edu/~vl/papers/stable.ps>, Section 2 (the definition of stable models) and Section 3 (the examples).
