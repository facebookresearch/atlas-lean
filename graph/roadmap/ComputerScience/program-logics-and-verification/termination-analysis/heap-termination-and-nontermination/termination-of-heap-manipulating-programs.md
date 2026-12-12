# Termination of heap-manipulating programs

For imperative programs manipulating linked dynamic data structures, combining separation-logic shape abstraction with integer length instrumentation constructs a sound arithmetic counter-program whose termination implies termination of the original heap program.

Augment each inductive list-segment predicate with a non-negative integer length parameter $\mathrm{ls}^k(x, y)$ ($k \in \mathbb{N}$), where $\mathrm{ls}^0(x, y) \iff (x = y \land \mathrm{emp})$ and $\mathrm{ls}^{k+1}(x, y) \iff \exists z.\, (x \neq y \land x \mapsto z \ast \mathrm{ls}^k(z, y))$. Given a heap-manipulating command $C$:

1. perform separation-logic shape analysis to compute finite abstract heap configurations with symbolic length variables $\vec{k} \in \mathbb{N}^m$;
2. translate every abstract heap transition (unfolding a non-empty segment $k' = k - 1$, allocating/prepending $k' = k + 1$, or splitting $k = k_1 + k_2$) into a linear integer transition relation over $\vec{k}$;
3. if the resulting arithmetic transition system terminates (for example via disjunctively well-founded linear ranking functions), then every concrete execution of $C$ from any heap matching the initial shape invariant terminates.

The theorem holds because concrete heap executions simulate abstract length-instrumented executions, so any infinite concrete heap trace would induce an infinite trace in the arithmetic abstraction.

## Depends on

- [Variance analyses from invariance analyses](variance-analyses-from-invariance-analyses.md)
- [Symbolic heaps with list segments](../../separation-logic-metatheory/symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Proof depends on

- [Variance analyses from invariance analyses](variance-analyses-from-invariance-analyses.md)
- [Symbolic heaps with list segments](../../separation-logic-metatheory/symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Sources

- B. Cook, A. Podelski and A. Rybalchenko, "Termination Proofs for Systems Code", *Proceedings of PLDI 2006*, ACM, 2006, pp. 415–426, [DOI 10.1145/1133981.1134029](https://doi.org/10.1145/1133981.1134029), Sections 3–4.
- S. Magill, M.-H. Tsai, P. Lee and Y.-K. Tsay, "Automatic Numeric Abstractions for Heap-Manipulating Programs", *Proceedings of POPL 2010*, ACM, 2010, pp. 211–222, [DOI 10.1145/1706299.1706326](https://doi.org/10.1145/1706299.1706326), Theorems 3.1 and 4.2.
