# Landi: undecidability of may-alias analysis

Exact pointer information is beyond reach: deciding whether two expressions may denote the same location at a program point is undecidable for languages with dynamic allocation.

**Theorem (Landi, 1992).** Consider a programming language with dynamic storage allocation, pointers with arbitrary levels of indirection, and loops. The may-alias problem, which asks for a given program point $p$ and two expressions $e_1, e_2$ whether there is an execution reaching $p$ at which $e_1$ and $e_2$ denote the same memory location, is undecidable. Undecidability holds for the interprocedural problem and also for the intraprocedural flow-sensitive problem in the presence of multiple levels of pointer indirection, so every may-alias algorithm must be a conservative approximation.

## Expansion

A formalization needs an operational semantics with a heap and pointer expressions, the definition of the may-alias relation as an existential question over reachable states, and a reduction from an undecidable problem. The reduction encodes the computation of a two-counter machine with a linked structure so that a specific aliasing relationship arises exactly when the machine halts.

The statement should fix which language features are assumed, since the problem becomes decidable if indirection depth or allocation is bounded, and should distinguish the may-alias from the must-alias formulation.

Key unstated prerequisites needed before this node is ready for formalization:

- An operational semantics with heap, allocation and multi-level pointer expressions.
- The may-alias relation defined over reachable states of the program.
- An encoding of two-counter machine computations by heap structures whose aliasing signals halting.

## Depends on

- [Andersen's inclusion constraints](../inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)
- [Steensgaard's analysis in almost linear time](../inclusion-and-unification-based-pointer-analysis/steensgaard-s-analysis-in-almost-linear-time.md)

## Proof depends on

- [Andersen's inclusion constraints](../inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)
- [Steensgaard's analysis in almost linear time](../inclusion-and-unification-based-pointer-analysis/steensgaard-s-analysis-in-almost-linear-time.md)
- [Context-free-language reachability](context-free-language-reachability.md)

## Sources

- W. Landi, "Undecidability of static analysis", ACM Letters on Programming Languages and Systems 1(4), 1992, 323–337, [https://doi.org/10.1145/161494.161501](https://doi.org/10.1145/161494.161501) (main theorems — undecidability of may-alias, intraprocedural and interprocedural).
