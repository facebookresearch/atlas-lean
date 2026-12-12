# Fully annotated GTLC terms

A term of the gradually typed λ-calculus is **fully annotated** if every λ-bound parameter has an explicit type annotation and the unknown type $?$ occurs nowhere in any of those annotations, including inside an arrow type. An omitted annotation stands for $?$ and therefore does not qualify. A term with no λ-binder satisfies the condition vacuously.

## Depends on

- [Gradual λ-terms](../../../syntax-and-consistency-of-gradual-types/tm.md)
- [Static gradual types](../../../syntax-and-consistency-of-gradual-types/is-static.md)

## Proof depends on

None (definition).

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [“Refined Criteria for Gradual Typing”](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274), SNAPL 2015, §2.1 (p. 276, definition of fully annotated), Figure 3 (p. 280, omitted annotations), and §4.1 (p. 282, the example with no binders).
