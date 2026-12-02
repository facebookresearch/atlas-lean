# A binary formulation for a semicontinuous variable

Let $0<a\le b$ be real. A real number $x$ belongs to $\{0\}\cup[a,b]$ if and only if there exists $z\in\{0,1\}$ with $az\le x\le bz$. Thus projecting this two-variable linear formulation onto $x$ gives exactly the permitted values.

If $z=0$, the two bounds force $x=0$; if $z=1$, they require $a\le x\le b$. Conversely, choose $z=0$ for zero and $z=1$ for a value in the interval. The gap below $a$ is lost if the switch is allowed to be fractional.

## Depends on

- [Mixed-integer linear programs and their relaxations](mixed-integer-linear-program.md)

## Proof depends on

None.

## Sources

- MOSEK, [*Modeling Cookbook*, version 3.4.0, chapter 9](https://docs.mosek.com/modeling-cookbook/mio.html), §9.1.2, equation (9.4) and its formulation.
