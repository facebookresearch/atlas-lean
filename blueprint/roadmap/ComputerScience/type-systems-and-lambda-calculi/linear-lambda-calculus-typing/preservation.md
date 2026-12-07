# Preservation

When every finite set of names misses some name (`[HasFresh Var]`), a
call-by-value step preserves the type in every context: if `Γ ⊢ t ∶ A` and `t` steps to `t'`,
then `Γ ⊢ t' ∶ A`.
