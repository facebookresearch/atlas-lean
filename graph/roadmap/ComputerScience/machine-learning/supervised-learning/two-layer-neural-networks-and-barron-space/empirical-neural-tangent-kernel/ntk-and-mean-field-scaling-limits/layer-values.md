# Layer Values

Layer values in NTK parameterization. At level zero these are the input coordinates.
For affine layer `l ≤ L`, the receiving unit has preactivation
`z = (∑ j, Wᵢⱼ * αⱼ) / Real.sqrt (width L d n l) + β * bᵢ`, where `α` is the preceding
level's value and `W` and `b` are the corresponding coordinates of `θ`.
The value is `σ z` on hidden levels `1` through `L`, `z` at the scalar output level `L + 1`,
and zero beyond the output.
