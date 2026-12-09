# Candidate conditioning sets for a pair

The candidate conditioning sets of size `d` for the
pair `(i, j)`, in the frozen order: the `d`-element sets of current neighbours of `i` other than `i`
and `j`, then the `d`-element sets of current neighbours of `j` other than `i` and `j`. On each side
use the order of the candidate conditioning sets from one side (`sideCandidates`). Concatenate the
two lists, keeping both occurrences of a set that appears on both sides. No candidate contains `i`
or `j`.
