# An integral determined by endpoint limits

Let $f:ℝ→E$ take values in a real Banach space and be locally integrable on $(0,∞)$. Let $a,b$ be positive reals and $L,R∈E$. Write $t⋅v$ for real scalar multiplication of $v∈E$ by $t$. Suppose $f(x)→L$ as $x↓0$, $f(x)→R$ as $x→∞$, and $x↦x^{-1}⋅(f(ax)-f(bx))$ is integrable on $(0,∞)$. Then its Lebesgue integral there equals $\log(b/a)⋅(L-R)$.

Source: Mathlib, [`Frullani.integral_Ioi_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/FrullaniIntegral.lean#L215 "Frullani.integral_Ioi_eq").
