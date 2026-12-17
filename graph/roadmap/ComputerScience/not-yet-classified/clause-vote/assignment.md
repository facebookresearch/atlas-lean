# Immediate-vote assignment on a variable order

Starting with a list of clauses, count for each of the two possible signs how many remaining
clauses contain that sign of the next variable. Assign the sign with more votes (true on a tie),
discard every clause it satisfies, and continue. Variables outside the order default to false.
The approximation guarantee uses an order without repeated variables.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's greedy construction; tie breaking and the handling of unused variables are made explicit here.
