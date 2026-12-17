# The real-linear Beltrami form of the planar conductivity equation

Let $D=\{x+iy:x^2+y^2<1\}$, and let $\sigma$ be a real measurable function on $D$ with $0<c\le\sigma\le C<\infty$ almost everywhere for constants $c,C$. Set $\mu=(1-\sigma)/(1+\sigma)$, so $\|\mu\|_{L^\infty(D)}<1$. Write $H^1(D)$ for the space of square-integrable functions whose first weak derivatives are square-integrable, and use $\partial=(\partial_x-i\partial_y)/2$ and $\bar\partial=(\partial_x+i\partial_y)/2$. For real $u\in H^1(D)$, the weak equation $\nabla\cdot(\sigma\nabla u)=0$ holds if and only if there is a real $v\in H^1(D)$ for which $f=u+iv$ satisfies $\bar\partial f=\mu\overline{\partial f}$ almost everywhere. Such a $v$ is unique up to an additive real constant: its weak derivatives are $v_x=-\sigma u_y$ and $v_y=\sigma u_x$. In particular, the imaginary part of any such Beltrami solution satisfies $\nabla\cdot(\sigma^{-1}\nabla v)=0$ in the weak sense.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)

## Proof depends on

None.

## Sources

- K. Astala and L. Päivärinta, "Calderón's inverse conductivity problem in the plane", Ann. of Math. 163(1) (2006), 265–299, doi:10.4007/annals.2006.163.265, §2, Lemma 2.1 and (2.1)–(2.4), pp. 271–272.
