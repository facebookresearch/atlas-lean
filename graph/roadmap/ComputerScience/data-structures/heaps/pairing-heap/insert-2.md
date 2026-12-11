# Insert

Insert a value, for `[LinearOrder α]`, by
`insert x none = some (.mk x [])` and
`insert x (some h) = some (link (.mk x []) h)`. The singleton node is
`link`'s first argument, and there is no invariant premise.
