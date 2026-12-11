# Read bounds for security typing

Given a policy $\Gamma : D \to SC$ into a partially
ordered type, a set of locations `reads` has data class $k$ if each location in `reads` belongs
to $D$ and has class at most $k$. The readers of an IMP expression are its syntactically
occurring locations; an expression with no readers can have any class. This folds covariant
data subtyping and the conversion from a location of class $j$ (a $j\,\mathrm{var}$) to its
value of class $j$ into the read bound.
