# Tm

Terms of `D_{<:}`: variables (`var`), type tags `{A = T}` (`typTag`), lambda
abstractions `λ(x : T) t` (`lam`), applications `x y` of a variable to a variable (`app`),
and let bindings `let x = t in u` (`letIn`). The values are the type tags and the
lambdas (`Tm.IsValue`).
