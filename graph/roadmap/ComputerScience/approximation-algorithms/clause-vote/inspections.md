# Literal membership tests in the immediate-vote sweep

At each variable, the two vote counts and the removal pass each inspect every surviving clause
once. Count one literal membership test per such inspection; no charge is assigned here to the
internal representation of a clause or to assignment lookup.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes a polynomial-time greedy scan; this counter specifies the work of the three passes used here.
