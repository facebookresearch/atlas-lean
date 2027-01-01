# Transport from spatial infinity for a quadratic velocity field

For real $C^1$ data $u(x,0)=f(x)$ on the whole real line consider $u_t+(1+x^2)u_x=0$. Set $a=\pi/2$ and $s=\arctan x-t$. On the whole plane the real $C^1$ solutions are exactly $u(x,t)=F(s)$ with $F\in C^1(\mathbb R)$ extending $h(s)=f(\tan s)$ from $(-a,a)$.

On the entire forward half-plane, including its initial line, a $C^1$ solution (with first derivatives continuous up to that line) exists if and only if both $f(x)$ and $(1+x^2)f'(x)$ have finite limits at $-\infty$. On the entire backward half-plane the same criterion holds at $+\infty$ instead. For a whole-plane solution both endpoint conditions are needed.

Assuming existence, values are uniquely determined at precisely the points with $s\ge-a$ for $t\ge0$ and with $s\le a$ for $t\le0$. Where $|s|<a$ the value is $f(\tan s)$; at the incoming threshold it is the corresponding one-sided limit. Beyond that threshold, initial data alone do not determine the solution.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- a page for the constancy of solutions along characteristics: a function continuous on the domain and $C^1$ inside, with $u_t+(1+x^2)u_x=0$ there, is constant on each curve $x=\tan(s+t)$, so $u=F(\arctan x-t)$;
- a page for the one-sided $C^1$ extension: a $C^1$ function on $(-a,a)$ extends to a $C^1$ function on $(-\infty,a)$ if and only if it and its derivative have finite limits at $-a$ (and symmetrically at $a$);
- a page for the existence of a $C^\infty$ bump function on $\mathbb R$ that is positive exactly on a given bounded open interval;
- the [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md) and the [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=48), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 1(a–c), printed p. 38, for the setting: the equation $u_t+(1+x^2)u_x=0$ with data $u(x,0)=f(x)$, and the questions of existence for $t>0$ and for $t<0$ and of the region where the solution is uniquely determined. The main result is derived here.
