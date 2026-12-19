# Integer threshold representation for decision lists

Every list-shaped tree over $n$
Boolean variables computes a single affine threshold: its output is true precisely when the
sum of the integer weights on the true variables, plus an integer offset, is positive.
Repeated occurrences of a variable are allowed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.23, p. 87, asks for linear threshold representations of decision lists; §5.1, p. 113, gives the threshold convention. The strict integer-weight representation for the stated list trees, including repeated queries, is proved here.
