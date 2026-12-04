# Assignment transition

An IMP assignment evaluates `e` in the input store `s`, updates
`x`, and steps to `skip`. It emits the updated low projection if `Γ x = false`, using the
release label if the assignment is marked. A write to a high variable is silent.
