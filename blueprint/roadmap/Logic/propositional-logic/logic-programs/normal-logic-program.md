# Normal logic program

Fix a set $\alpha$ of ground atoms. A [ground normal rule](../../../ComputerScience/programming-languages/synchronous-and-logic-programming/effects-modules-and-logic-programming/part-02/ground-rule.md)

$$a \leftarrow b_1, \dots, b_m, \mathrm{not}\ c_1, \dots, \mathrm{not}\ c_n \qquad (m, n \ge 0)$$

over $\alpha$ has the *head* $a \in \alpha$, the finite *positive body* $\{b_1, \dots, b_m\} \subseteq \alpha$ and the finite *negative body* $\{c_1, \dots, c_n\} \subseteq \alpha$; $\mathrm{not}$ is negation as failure. A *finite ground normal logic program* over $\alpha$ is a finite set of ground normal rules over $\alpha$.

## Remarks

Hitzler (Definition 2.1) defines a normal logic program as a finite set of universally quantified clauses $A \leftarrow A_1, \dots, A_n, \neg B_1, \dots, \neg B_m$, where $\neg$ in a body is negation as failure, written $\mathrm{not}$ here; its ground instances are rules over the Herbrand base. A rule is *definite* if its negative body is empty, and a program is *definite* if all its rules are. Since a body is read as a conjunction, the order and repetition of its atoms carry no meaning, and the bodies are finite sets.

A program with variables stands for the set of its ground instances over its Herbrand universe; the pages of this folder treat finite ground programs only.

## Sources

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Definition 2.1 (normal logic programs and definite programs) and Example 2.2 (ground instances), p. 4.
- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.8: normal rules and programs, those without classical negation.
