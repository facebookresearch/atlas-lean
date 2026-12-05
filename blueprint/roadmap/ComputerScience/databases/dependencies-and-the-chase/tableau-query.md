# Tableau query

A tableau query over the input attribute type `A`, with variables in `V`
and a finite output index type `O`, is a pair `(T, t)` without constants: the tableau `T`, a
finite set of free tuples `A → V`, and the summary `t : O → V`, such that every summary
variable occurs in some row of `T`. `O` is unrelated to `A`; it may be empty (a Boolean query)
and `t` may repeat variables.
