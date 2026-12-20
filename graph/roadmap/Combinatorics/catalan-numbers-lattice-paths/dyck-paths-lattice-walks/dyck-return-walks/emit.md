# Emit label instructions with a pending reverse-label stack

Given reference label, current vertex, stack, parentheses and outward colors, a push swaps the
reference with the top before rotating. A pop follows the saved inverse label. The computation
stops on an unmatched pop or a push without a color; a valid complete input needs neither case.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.4(1), p. 123, asks for a return-probability bound. This finite encoder with explicit reverse labels is constructed here.
