# Minimum-score selection

From a list of open nodes and a score in a linearly ordered
type, select the least lexicographic pair of score and zero-based list index. Return the index,
or `none` for an empty list. The score sees the endpoint, the prefix applied to the empty suffix,
and the stored cost.
