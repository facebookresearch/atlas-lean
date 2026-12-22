# Extending both words gives an inclusion-exclusion law for alignment counts at each size

For positive size, dropping either first letter counts the selections that omit at least
one of them, with those omitting both counted twice. Using both is possible only for
equal letters and contributes the previous size on the two tails. At size zero the
empty pair is unique. Grouping by spellings gives a sum of products of the two separate
embedding counts, not merely a count of distinct common words.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1, §1.5, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines subsequence selection. Proved here.
