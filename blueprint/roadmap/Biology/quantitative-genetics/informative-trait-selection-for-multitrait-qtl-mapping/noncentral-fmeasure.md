# Noncentral FMeasure

Noncentral `F(2,d;λ)` law: `(Z₁² + Z₂²)/2` divided by `V/d`, with independent
`Z₁ ~ N(√λ,1)`, `Z₂ ~ N(0,1)`, and `V ~ χ²_d`. The interpretation uses `λ ≥ 0`;
for negative inputs `Real.sqrt` is totalized to zero. Positive `d` makes this a probability
measure, and division on the null event `V = 0` retains Lean's totalized value.
