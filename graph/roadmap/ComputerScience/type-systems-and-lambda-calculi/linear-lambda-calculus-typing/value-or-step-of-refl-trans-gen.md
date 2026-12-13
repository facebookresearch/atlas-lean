# Type safety: closed typed terms reach only values or reducible terms

When every finite set
of names misses some name (`[HasFresh Var]`), every term reached by call-by-value steps from a
closed typed term is a value or takes another step. This instantiates
`TypeSafety.final_or_step_of_reflTransGen` with `Step`, `Value` and closed typing.
