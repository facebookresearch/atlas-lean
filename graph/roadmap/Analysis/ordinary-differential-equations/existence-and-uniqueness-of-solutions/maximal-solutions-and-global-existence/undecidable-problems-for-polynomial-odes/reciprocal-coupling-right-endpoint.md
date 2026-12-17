# A reciprocal coupling forces a finite right endpoint under eventually uniformly positive drift

Let $n\ge 1$ be an integer, let $p:\mathbb R^{n+1}\to\mathbb R^n$ have real polynomial components, and let $a\in\mathbb R^n$. Assume the solution $x$ of $x'=p(t,x)$, $x(0)=a$, is defined for all $t\ge 0$. Fix an index $j\in\{1,\ldots,n\}$ and an integer $m\ge 1$, and put $g(t)=x_j(t)-(m-\tfrac12)$. Adjoin the equations

$$
z_1'=x_j-(m-\tfrac12),\qquad z_2'=((m-\tfrac12)-x_j)z_2^2,\qquad z_1(0)=z_2(0)=-1.
$$

Let $\beta$ be the right endpoint of the maximal interval of the augmented initial-value problem, and set $Z(t)=-1+\int_0^t g(s)\,ds$ for $t\ge 0$. On $0\le t<\beta$, the new coordinates are $z_1(t)=Z(t)$ and $z_2(t)=1/Z(t)$. If $g(t)\le -3/16$ for all $t\ge 0$, then $\beta=+\infty$. If there is a real $T\ge 0$ such that $g(t)\ge 3/16$ for every $t\ge T$, then $\beta$ is the first positive zero of $Z$, and $z_2(t)\to-\infty$ as $t\uparrow\beta$.

## Depends on

- [Extensions and maximal solutions of an ordinary differential equation](../extensions-and-maximal-solutions.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../ode-maximal-solution-exit-compact.md)

## Sources

- Daniel S. Graça, Jorge Buescu and Manuel L. Campagnolo, "Boundedness of the domain of definition is undecidable for polynomial ODEs", Electronic Notes in Theoretical Computer Science 202 (2008), pp. 49–57, doi:10.1016/j.entcs.2008.03.007; authors' copy dated July 2, 2007, Section 4, proof of Theorem 12, equations (5)–(6) and the following argument, p. 7; Section 2, Proposition 4, p. 4, for existence, uniqueness and continuation.
