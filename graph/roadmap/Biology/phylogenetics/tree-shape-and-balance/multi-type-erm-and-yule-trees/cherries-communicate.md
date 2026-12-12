# Condition (∗): every cherry type leads to every cherry type

A cherry type is a pair
`(i, s)` of a branch-point type `i` and an unordered pair `s` of leaf types. A cherry of type
`(i, s)` leads in one step to a cherry of type `(j, t)` when `j` is one of the leaf types in `s`
and the propagation probability that a leaf of type `j` receives two new leaves whose types form
`t` is positive: branching at its leaf of type `j` can then attach a cherry of type `(j, t)`. The
condition holds when each of the six cherry types leads to each of them in finitely many steps.
The source's Remark 2.7 relaxes the condition to the cherry types that can appear; this condition
does not.

## Sources

- L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*, Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6; numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version read), Theorem 2.6 and Remark 2.7, p. 11.
