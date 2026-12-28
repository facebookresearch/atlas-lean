# The first period doubling of the logistic map

For $3<r\le4$, the logistic map $f_r(x)=rx(1-x)$ on $[0,1]$ has exactly one orbit of least period two. Its two points and its two-step multiplier are

$$
x_\pm=\frac{r+1\pm\sqrt{(r-3)(r+1)}}{2r},\qquad
(f_r^2)'(x_-)=(f_r^2)'(x_+)=4+2r-r^2.
$$

This cycle is locally asymptotically stable for $3<r<1+\sqrt6$ and repelling for $1+\sqrt6<r\le4$. As $r$ decreases to $3$, both points approach the fixed point $2/3$. There is no orbit of least period two for $0\le r\le3$.

Stability and repulsion of the cycle mean local asymptotic stability and repulsion, respectively, of **each** point as a fixed point of the return map $f_r^2=f_r\circ f_r$. Thus, near an attracting pair, the even iterates converge to the nearby member and the odd iterates converge to the other.

## Finding the cycle, not just a return

Write $f_r^2=f_r\circ f_r$, not the square of the value. Fixed points of $f_r$ also solve $f_r^2(x)=x$. Separate them before counting:

$$
f_r^2(x)-x=(f_r(x)-x)\bigl(r^2x^2-r(r+1)x+(r+1)\bigr).
$$

For $r>0$ the discriminant of the quadratic is $r^2(r+1)(r-3)$. At $r=0$ the map is constant. At $r=3$ the quadratic has just the double root $2/3$, already fixed. For $r>3$ its roots are distinct and interior: $0<\sqrt{(r-3)(r+1)}<r-1$. Neither is a fixed point: the quadratic equals $r+1$ at zero and $3-r$ at $1-1/r$. Each root returns in two steps but not one, so $f_r$ exchanges them. They give one orbit, not two.

## Which return is stable?

A perturbation near $x_-$ sees both slopes before it comes back. The chain rule gives the product $f_r'(x_-)f_r'(x_+)$. Since $f_r'(x_\pm)=-1\mp\sqrt{(r-3)(r+1)}$, the product is $1-(r-3)(r+1)$. It decreases from $+1$ to $-1$ as $r$ runs from $3$ to $1+\sqrt6$. Apply the strict fixed-point test to the **second iterate**; at the upper endpoint equality makes that test inconclusive. The birth of the attracting cycle on the side where the old fixed point repels is the first period doubling (flip).

## Expansion

Statement prerequisites:

- [Fixed points and multipliers of the logistic map](fixed-points.md)

Proof prerequisites:

- [Fixed points and multipliers of the logistic map](fixed-points.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- M. Leingang, [*The Logistic Map*, “Two-cycles”](https://legacy-www.math.harvard.edu/archive/118r_spring_99/doc/proj/2/Logistic.nb.pdf#page=4), Harvard Math 118 (1999), pp. 4–5: roots of the second-iterate equation, the derivative there and the $r=3.2$ example.
- R. M. May, [“Simple mathematical models with very complicated dynamics”](https://genchanghsu.github.io/2021_Fall_Introduction_to_Theoretical_Ecology/Additional%20readings/May_1976_Nature.pdf#page=3), *Nature* 261 (1976), pp. 460–461, equations (7)–(10) and Figures 2–3: distinguish a fixed point from a two-cycle and use the return slope.
