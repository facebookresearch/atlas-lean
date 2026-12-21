# Linear invariant and chunk merging

The key alphabet is finite. For each key multiply its final net count by the sign fixed by that
cell's seed. Their sum is exactly the change in that cell. Two chunks processed from zero with
the same seeds can therefore be combined by componentwise addition, with no rereading of updates.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76; the counter rule is given there. The signed fold invariant and merge formula are checked here.
