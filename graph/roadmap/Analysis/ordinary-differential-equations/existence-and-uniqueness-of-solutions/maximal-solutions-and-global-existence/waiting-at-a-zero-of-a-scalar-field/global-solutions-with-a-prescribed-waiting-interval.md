# Global solutions with a prescribed waiting interval

For real $a\le0\le b$, define a path on the entire real line by

$$x_{a,b}(t)=\begin{cases}
-(t-a)^2/4,& t<a,\\
0,&a\le t\le b,\\
(t-b)^2/4,&t>b.
\end{cases}$$

It is a continuously differentiable solution of $x'=\sqrt{|x|}$ with $x(0)=0$, including at the two joins, where its derivative is zero. Its zero set is the prescribed interval $[a,b]$. Different waiting intervals thus give different solutions of the same initial value problem. They are all maximal in time: each is already defined on $\mathbb R$. This family exhibits nonuniqueness; it is not asserted to list every solution.

## Depends on

- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Positive branch of the square-root equation](positive-branch-of-the-square-root-equation.md)
- [Gluing $C^n$ functions on adjacent closed intervals](../../../../real-functions/differential-calculus/smooth-functions-and-higher-derivatives/cont-diff-on-piecewise-icc.md): the quadratic and constant pieces have equal values and first derivatives at their common endpoints; if $a=b$ the two quadratics meet directly.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=22), AMS Graduate Studies in Mathematics 140, §1.3, (1.35) and its graph, p. 11; §2.6, remark after Theorem 2.13, p. 51 (global nonunique maximal solutions of this equation).
