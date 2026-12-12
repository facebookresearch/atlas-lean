# Runs

`Runs op t x a calls`: running `op` (membership, insertion, deletion or strict successor) on `t`
at key `x` returns the answer `a`, and `calls` lists its immediate child invocations, into a cluster
or the summary, including trivial ones but not their descendants. Each recursive premise supplies
the result actually used by its parent. Creating an empty cluster's singleton and clearing a
singleton cluster are local.
