# The prior as pseudo-mutations

For `a, b > 0`, updating the prior `Beta(a, b)` by `m₁`
shared among `n₁` mutations, and then the resulting `Beta(a + m₁, b + n₁ - m₁)` by `m₂` shared
among `n₂`, gives the posterior for the pooled counts `m₁ + m₂` among `n₁ + n₂`: the prior
parameters add to the counts as `a` shared and `b` private mutations would.
