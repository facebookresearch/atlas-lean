# Closing commutes with substituting a term free of the closed name

Let `x` and `y` be
distinct names and let `s` and `t` be locally nameless terms such that `y` is not free in `s`.
Substituting `s` for `x` in `t` and then closing `y` at index `k` gives the same term as closing
`y` at index `k` in `t` and then substituting `s` for `x`. This generalizes
`closeRec_subst_fvar_of_ne`, which is the case where `s` is a free variable other than `y`.
