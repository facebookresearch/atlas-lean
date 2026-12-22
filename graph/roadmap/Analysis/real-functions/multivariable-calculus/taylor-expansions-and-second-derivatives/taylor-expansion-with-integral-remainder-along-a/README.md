# Taylor expansion with integral remainder along a segment

Let $E$ be a real normed space, $F$ a real Banach space, $f:E→F$, $x,y∈E$, and $n$ a natural number. Suppose $f$ is $C^{n+1}$ at each $x+ty$ with $0≤t≤1$. Write $D_y^k f(z)$ for the $k$th Fréchet derivative at $z$ evaluated on $k$ copies of $y$, taking $D_y^0 f(z)=f(z)$. Then

$$f(x+y)=\sum_{k=0}^{n}\frac{D_y^k f(x)}{k!}+\frac{1}{n!}\int_0^1(1-t)^n D_y^{n+1}f(x+ty)\,dt.$$

The integral is the vector-valued Bochner integral, with real coefficients acting by scalar multiplication.

## Idea

Restricting $f$ to the line $t↦x+ty$ turns a single spatial displacement into one time step. At order zero the integral measures all the change along that path.

## Statements

- [Taylor expansion from one endpoint of a segment to the other](taylor-expansion-from-one-endpoint-of-a-segment.md) (`map_add_eq_sum_add_integral_iteratedFDeriv`)
