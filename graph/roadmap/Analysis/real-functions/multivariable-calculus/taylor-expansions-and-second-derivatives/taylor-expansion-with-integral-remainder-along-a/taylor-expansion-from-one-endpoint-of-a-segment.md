# Taylor expansion from one endpoint of a segment to the other

Let $E$ be a real normed space, $F$ a real Banach space, $f:E→F$, $x,y∈E$, and $n$ a natural number. Suppose $f$ is $C^{n+1}$ at each $x+ty$ with $0≤t≤1$. Write $D_y^k f(z)$ for the $k$th Fréchet derivative at $z$ evaluated on $k$ copies of $y$, taking $D_y^0 f(z)=f(z)$. Then

$$f(x+y)=\sum_{k=0}^{n}\frac{D_y^k f(x)}{k!}+\frac{1}{n!}\int_0^1(1-t)^n D_y^{n+1}f(x+ty)\,dt.$$

The integral is the vector-valued Bochner integral, with real coefficients acting by scalar multiplication.

Source: Mathlib, [`map_add_eq_sum_add_integral_iteratedFDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/TaylorIntegral.lean#L68 "map_add_eq_sum_add_integral_iteratedFDeriv").
