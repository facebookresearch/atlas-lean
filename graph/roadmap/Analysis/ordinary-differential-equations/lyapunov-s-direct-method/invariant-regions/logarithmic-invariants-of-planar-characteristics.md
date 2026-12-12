# Logarithmic first integrals of a planar characteristic center and saddle

On the punctured plane consider real $C^1$ solutions of the two transport equations

$$ (1+x^2)y\,u_x\ \pm\ (1+y^2)x\,u_y=0. $$

Set $X=h(x)$ and $Y=h(y)$, where $h(v)=\operatorname{sgn}(v)\sqrt{\log(1+v^2)}$ and $h(0)=0$.

- For the **minus sign**, the solutions are exactly $u=G(X^2+Y^2)$ with $G\in C^1((0,\infty))$. Such a solution extends continuously to the origin exactly when $G(s)$ has a finite limit as $s\downarrow0$.
- For the **plus sign**, put $P=X+Y$, $Q=X-Y$ and $s=PQ=\log(1+x^2)-\log(1+y^2)$. Choose $F_+,F_-\in C^1(\mathbb R)$ with $F_+(0)=F_-(0)=a$ and $F_+'(0)=F_-'(0)$. The solutions are exactly $u=F_+(s)$ on $P>0$, $u=F_-(s)$ on $P<0$, and $u=a$ on the punctured line $P=0$. Each extends continuously to the origin with value $a$. The two branch functions need not agree away from $s=0$.

For the center, each positive level of $X^2+Y^2$ is one characteristic circle. For the saddle, each nonzero level of $PQ$ has two characteristic branches, distinguished by the sign of $P$; its zero level on the punctured plane consists of four separate rays. A single function of $PQ$ need not describe the solution on both branches.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the derivatives must be continuous throughout the punctured plane, including the nonzero points of either characteristic axis. Only a continuous extension is asked for at the origin.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): $h$ is an increasing smooth diffeomorphism onto the line. Near zero write $h(v)=v\sqrt{\log(1+v^2)/v^2}$ with the quotient extended by its convergent series, so $h^\prime(0)=1$. Elsewhere $h^\prime(v)(1+v^2)=v/h(v)>0$. The transformed characteristic field is the strictly positive scalar $(x/X)(y/Y)$ times $(Y,\pm X)$, with either ratio interpreted as one at zero. Multiplying a vector field by a positive scalar preserves its unparametrized integral curves. For the minus sign these are the full circles. Evaluating a solution on the positive $X$ axis gives its $C^1$ radial profile, and that axis also tests continuity at the origin.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): for the plus sign the characteristic derivative in $(P,Q)$ is proportional to $P\partial_P-Q\partial_Q$. Along $(e^tP,e^{-t}Q)$ the derivative vanishes, so the value is constant. For $P\ne0$ evaluate where $P=1$ or $P=-1$ to get the two $C^1$ profiles. As $P$ crosses zero at $Q=1$, continuity of the value and of its $P$ derivative forces the two stated matching conditions. On each side the gradient in these coordinates is $(QF_\pm^\prime(s),PF_\pm^\prime(s))$; hence matching is sufficient for a $C^1$ solution across $P=0$, also when $Q<0$. Finally $PQ\to0$ at the origin from every direction and either branch tends to $a$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.1, Problem 3, printed p. 39, referring to Problem 2(a,b) on the same page for the punctured domain and the test of continuity at the origin. The classification of the two nonlinear transport equations, including continuity at the origin, is posed as an exercise in Problem 3, printed p. 39. The relation between transport equations and their characteristic curves is §2.1.1, (2.1.1)–(2.1.2), p. 27.
