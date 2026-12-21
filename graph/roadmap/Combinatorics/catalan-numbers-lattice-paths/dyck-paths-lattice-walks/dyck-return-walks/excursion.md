# Return word driven by a Dyck path and outward colors

Given a fixed start $v$, a reference label $r$ with decidable label equality, a Dyck word $p$
with $h$ openings and $h$ colors in opening order, emit one actual label per step. At a push
swap $r$ with the pending reverse label (identity at empty stack); at a pop emit the pending
reverse label. For the injective family below, all colors except possibly the first avoid $r$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.4(1), p. 123, asks for a Catalan lower bound. The reverse-label stack and color permutation are the explicit encoding used here.
