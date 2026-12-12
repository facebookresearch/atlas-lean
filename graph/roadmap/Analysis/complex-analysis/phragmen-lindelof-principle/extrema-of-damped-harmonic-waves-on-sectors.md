# Exact boundary extrema of exponentially decaying harmonic functions on sectors

On the closed sector $D_m=\{(x,y): |y|\le mx\}$ write $u=e^{-x}\sin y$ and $w=e^{-x}(\cos y-\sin y)$. The following are the global extrema; each displayed point of attainment is unique.

- On $D_1$, $u$ has maximum $e^{-\pi/4}/\sqrt2$ at $(\pi/4,\pi/4)$ and its negative as minimum at $(\pi/4,-\pi/4)$.
- On $D_{\sqrt3}$, $u$ has maximum $\tfrac{\sqrt3}{2} e^{-\pi/(3\sqrt3)}$ at $(\pi/(3\sqrt3),\pi/3)$ and its negative as minimum at $(\pi/(3\sqrt3),-\pi/3)$.
- On $D_{1/\sqrt3}$, $-u$ has maximum $\tfrac12 e^{-\pi/(2\sqrt3)}$ at $(\pi/(2\sqrt3),-\pi/6)$ and its negative as minimum at $(\pi/(2\sqrt3),\pi/6)$.
- On $D_1$, $w$ has maximum $1$ at the vertex and minimum $-e^{-\pi/2}$ at $(\pi/2,\pi/2)$.

Although the sectors are unbounded, neither the maximum nor the minimum is lost at infinity.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): the functions are harmonic on the plane: for each, its second $x$ derivative is the function itself and its second $y$ derivative is its negative.

## Proof depends on

- [Weak maximum principle for harmonic functions](../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): apply the bounded-domain maximum principle to each function and its negative on $D_m^\circ\cap\{x^2+y^2<R^2\}$. On the circular boundary $x\ge R/\sqrt{1+m^2}$, so the absolute value is at most $\sqrt2 e^{-R/\sqrt{1+m^2}}$. This tends to zero uniformly. Each pair of rays contains both positive and negative values, so the arc cannot compete with the largest or smallest ray value for large $R$.
- [Strong maximum principle for planar harmonic functions](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-of-is-max-on-complex.md): the nonconstant harmonic functions cannot attain either extremum in the sector interior. On its upper ray put $y=s$, $x=s/m$ with $s\ge0$. The sine profile becomes $e^{-s/m}\sin s$, with derivative $e^{-s/m}(\cos s-\sin s/m)$. Its stationary points are $s=\arctan(m)+j\pi$ for $j\ge0$. The signs alternate and the magnitudes decrease by the factor $e^{-\pi/m}$ at each step. The opposite ray changes the sign. This gives the first three rows, including the switch of rays for $-u$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): for $w$ on the upper and lower rays the respective profiles are $e^{-s}(\cos s-\sin s)$ and $e^{-s}(\cos s+\sin s)$. Their derivatives are $-2e^{-s}\cos s$ and $-2e^{-s}\sin s$, giving monotonicity between successive zeros. Both start at $1$. The first negative minima are $-e^{-\pi/2}$ on the upper ray and $-e^{-\pi}$ on the lower; all later extrema on either ray have smaller absolute value than the first of the same sign there. This proves the last row and uniqueness.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=276), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The extrema and their locations are posed as an exercise in Chapter 7, Problems 10–13, printed pp. 266–267; the truncation by a disk is the hint to Problem 10.
