# Immediate voting satisfies at least half of the nonempty clauses

For any list of nonempty clauses and any permutation of the variables, the displayed greedy
assignment satisfies at least half the list, hence at least half as many clauses as an optimum.
The conclusion holds in particular for clauses of width at most three. Duplicated clauses count
separately; a clause containing both signs of a variable can be satisfied by either sign.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source's half guarantee is for MAX 3SAT. The charging proof below works for arbitrary nonempty widths and any full scan order.
