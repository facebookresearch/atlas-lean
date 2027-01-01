# Logarithmic first integrals of a planar characteristic center and saddle

On the punctured plane consider real $C^1$ solutions of the two transport equations

$$ (1+x^2)y\,u_x\ \pm\ (1+y^2)x\,u_y=0. $$

Set $X=h(x)$ and $Y=h(y)$, where $h(v)=\operatorname{sgn}(v)\sqrt{\log(1+v^2)}$ and $h(0)=0$.

- For the **minus sign**, the solutions are exactly $u=G(X^2+Y^2)$ with $G\in C^1((0,\infty))$. Such a solution extends continuously to the origin exactly when $G(s)$ has a finite limit as $s\downarrow0$.
- For the **plus sign**, put $P=X+Y$, $Q=X-Y$ and $s=PQ=\log(1+x^2)-\log(1+y^2)$. Choose $F_+,F_-\in C^1(\mathbb R)$ with $F_+(0)=F_-(0)=a$ and $F_+'(0)=F_-'(0)$. The solutions are exactly $u=F_+(s)$ on $P>0$, $u=F_-(s)$ on $P<0$, and $u=a$ on the punctured line $P=0$. Each extends continuously to the origin with value $a$. The two branch functions need not agree away from $s=0$.

Call a characteristic an orbit of the coefficient field $((1+x^2)y,\pm(1+y^2)x)$ on the punctured plane. For the center, each positive level of $X^2+Y^2$ is one characteristic, a circle in the coordinates $(X,Y)$. For the saddle, each nonzero level of $PQ$ has two characteristic branches, distinguished by the sign of $P$; its zero level on the punctured plane consists of four separate rays. A single function of $PQ$ need not describe the solution on both branches.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md), for the smooth inverse of $h$.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md), for maximal integral curves of the coefficient field.
- A page stating that $h$ is a smooth increasing diffeomorphism of $\mathbb R$ with $(1+v^2)h'(v)>0$.
- A page stating that maximal integral curves of a smooth planar vector field are unique through each point, so that distinct characteristics are disjoint.
- A page stating that the $C^1$ solutions of $Yw_X-Xw_Y=0$ on the punctured plane are the $C^1$ functions of $X^2+Y^2$.
- A page stating that a $C^1$ solution of $Pz_P-Qz_Q=0$ on the punctured plane is constant along each curve $(e^tP,e^{-t}Q)$.
- A page defining a characteristic of a first-order linear transport equation as an orbit of its coefficient field.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), for the setting and conventions used here: the two transport equations on the punctured plane, and the question of continuity at the origin, are posed as an exercise in Problems to §2.1, Problem 3, printed p. 39, which refers to Problem 2(a,b) on the same page for the punctured domain and the test of continuity at the origin; and the relation between transport equations and their characteristic curves is §2.1.1, (2.1.1)–(2.1.2), p. 27. The main result is derived here.
