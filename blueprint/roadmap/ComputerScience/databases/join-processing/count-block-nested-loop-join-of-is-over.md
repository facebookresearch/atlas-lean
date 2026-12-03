# Multiplicities of block nested-loop join, for every partition into blocks

If the
tuples of `rs.flatten` are over `S`, those of `ss.flatten` over `S'`, and `w` is over `S ∪ S'`,
then the number of occurrences of `w` in the output is the product of the numbers of
occurrences of `w.restrict S` in `rs.flatten` and of `w.restrict S'` in `ss.flatten`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`.
