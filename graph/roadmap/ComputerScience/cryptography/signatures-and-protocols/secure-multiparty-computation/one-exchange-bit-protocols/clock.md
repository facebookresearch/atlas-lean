# Polynomial gate clock

The clock of a program is a polynomial in the security parameter
$k$: a table and a coin cost $1$, sequential composition adds the clocks, keeping the input and
embedding a closed program add nothing, iterating a body $q(k)$ times multiplies its clock by $q$,
and a scan of $q(k)$ cells costs $q$, one per cell read, end markers included.

## Sources

- Derived here.
