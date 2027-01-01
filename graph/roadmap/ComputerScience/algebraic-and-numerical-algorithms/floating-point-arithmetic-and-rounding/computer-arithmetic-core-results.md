# Computer arithmetic: core results

How numbers are represented and combined inside a computer: formats and rounding, exactness of basic operations, division and square root by iteration, redundant digits and correctly rounded functions.

Mathematics Subject Classification (MSC2020): 65Y04.

## Depends on

- [IEEE operations agree with rounding in the normal range](floating-point-rounding/ieee-operations-agree-with-rounding-in-the-normal-range.md)
- [Dekker's error-free product without a fused multiply-add](floating-point-rounding/dekker-two-product.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Correctly rounded division by Newton iteration with a fused multiply-add
2. Correctly rounded square root by Newton iteration
3. Exact recovery of the residual of a floating-point division step with one fused multiply-add under a small quotient error and no underflow
4. Digit-recurrence division with redundant quotient digits
5. Avizienis signed-digit addition without carry propagation
6. Carry-save addition and Wallace tree multiplication
7. Booth recoding and correctness of radix-four multiplication
8. Radix conversion with the shortest decimal that rounds back
9. Worst cases for correct rounding of the exponential function

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Floating-point rounding](floating-point-rounding/README.md)
- [Word-size modular arithmetic and number-theoretic transforms](../primality-and-modular-arithmetic/word-size-modular-arithmetic-and-ntt/README.md)
- [Circuit constructions and gate bases](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/README.md)
- [Rounding error analysis](rounding-error-analysis/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 65Y04, for the scope of the subject.
