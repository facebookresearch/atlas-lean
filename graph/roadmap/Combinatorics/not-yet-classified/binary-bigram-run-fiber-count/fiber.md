# A feasible switch skeleton gives one multichoose factor for each bit’s stay count

For $k$ switches, the list of switch destinations fixes both directed off-diagonal
bigram counts and the final bit. A proposed pair of off-diagonal counts whose sum is
$k$ must be the counts of that list. With $x,y$ stays at the two bits, the product
counts distinct suffixes, not just collections of unordered pairs. The first symbol
is fixed and is not repeated at the end to form a cyclic bigram.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1, §1.5, positions and substrings, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives finite substrings. The exact type count is local. Proved here.
