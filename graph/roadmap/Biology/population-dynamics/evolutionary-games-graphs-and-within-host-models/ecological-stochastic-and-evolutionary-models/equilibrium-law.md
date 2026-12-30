# Equilibrium Law

Equilibrium and stability assertions for the reaction field with positive rates and real `k`.
Write `g = b₁b₂ − c₁c₂`, `U(v) = (a₁ − c₁v)/b₁` and `Q(v) = Av² + Bv + C`, where
`A = kc₁g`, `B = kc₁c₂a₁ − (b₁ + ka₁)g`, `C = b₁²a₂ − (b₁ + ka₁)c₂a₁`.
The axial zeros are precisely the origin and the two single-species carrying capacities.
Positive zeros are precisely `(U(v),v)` for roots of `Q` in `(0,a₁/c₁)`, even if `A = 0`.
If `b₁b₂ > 2c₁c₂`, `k < (b₁²a₂ − a₁c₂b₁)/(a₁²c₂)`, `D = B² − 4AC > 0` and both
`x = (−B − √D)/(2A)` and `y = (−B + √D)/(2A)` lie in that interval, then `k > 0`, `x < y`,
these give exactly two positive zeros, and `(U(x),x)` and `(0,a₂/b₂)` are locally exponentially
stable relative to forward solutions. A zero denominator gives zero; a negative radicand gives
zero. Stability is a uniform exponential decay estimate for solutions defined for all
nonnegative times, not a claim of existence.
