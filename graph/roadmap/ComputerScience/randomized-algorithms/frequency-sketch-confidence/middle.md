# Integer upper median of block numerators

Sort the block indices by their integer numerators and select index $\lfloor r/2\rfloor$.
For an even positive number of blocks this chooses the upper middle value. All blocks
share the same denominator, so one division by $t$ at output suffices.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(4), p. 76; the exercise asks to amplify confidence. This finite selection and tie convention implement the median here.
