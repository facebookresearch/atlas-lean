# Evaluation is call-by-name reduction to an abstraction

When a fresh name can be chosen
outside every finite set of names (`HasFresh Var`) and names have decidable equality, a closed
term `M` evaluates to `V` if and only if `M` reduces to `V` by call-by-name reduction and `V` is an
abstraction.
