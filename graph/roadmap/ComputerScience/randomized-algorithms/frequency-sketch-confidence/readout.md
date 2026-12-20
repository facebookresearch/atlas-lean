# Upper median read from the entire counter bank

Rows index independent groups; columns index the copies averaged in each group. Rank the
integer numerators first, then divide the selected one by the common positive column count.
This preserves ties and avoids rounding or floating-point comparisons.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(4), p. 76; this particular median of the counter-square means implements the requested confidence amplification.
