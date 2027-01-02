# The Fermat Hessian cubic has a rational flex and a short Weierstrass model

Write $F(x,y,z)=9x^3+y^3+z^3-6xyz$ in homogeneous coordinates over a field in which $6\neq0$,
that is, of characteristic neither $2$ nor $3$. Its partial derivatives vanish simultaneously
only at the zero vector. At $P=[0:1:-1]$ the gradient is $(6,3,3)$; on the tangent $2x+y+z=0$
the restriction of $F$ is $x^3$, so $P$ is a flex. An invertible linear map sends $P$ to
$[0:1:0]$, its tangent to $W=0$, and the cubic to $V^2W=U^3-4320UW^2-109296W^3$ in coordinates
$[U:V:W]$.

The hypothesis $6\neq0$ is an auto-param closed by `norm_num` in every field of characteristic
zero; the characteristic-zero case, over $\mathbb{Q}$ in particular, is a special case. It cannot be
dropped: in characteristic $2$ or $3$ the conclusion fails, since any linear map with the stated
coordinates sends $(1,0,0)$, respectively $(1,1,0)$, to $0$.

## Sources

- posed as an exercise in F. Lemmermeyer, [*Elliptic Curves*, Homework 3](http://www.fen.bilkent.edu.tr/~franz/ta/ehw03.pdf), problem 3, p. 1. The coefficients, transformation, and the formulation in characteristic not $2$ or $3$ are derived here.
