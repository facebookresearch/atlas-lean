# Type safety: closed typed terms never get stuck

When every finite set of names misses
some name (`[HasFresh Var]`), no term reached by call-by-value steps from a closed typed term is a
normal form that is not a value. This instantiates `TypeSafety.not_stuck_of_reflTransGen` with
`Step`, `Value` and closed typing.
