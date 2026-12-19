# Value and gradient along a first-order characteristic

Let $u$ be a real $C^2$ function on an open set in $\mathbb R^n$, and suppose $F(x,u(x),\nabla u(x))=0$ for $F(x,v,p)$ of class $C^1$ near this graph. Parameterize a spatial curve $x(t)$ on an open interval $I$ with values in the open set by $\dot x=F_p(x,u(x),\nabla u(x))$. Writing $v(t)=u(x(t))$ and $p(t)=\nabla u(x(t))$, its lift satisfies

$$\dot x=F_p,\qquad \dot p=-F_x-F_v p,\qquad \dot v=p\cdot F_p,$$

with all partial derivatives of $F$ evaluated at $(x(t),v(t),p(t))$. If $F$ is independent of the value variable $v$, the first two equations close on $(x,p)$ as Hamilton’s equations with Hamiltonian $F(x,p)$; the last equation recovers the value from its initial value by integration, $v(t) = v(s) + \int_s^t p \cdot F_p$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=53), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.2, equation (2.2.2), p. 42; (2.2.5)–(2.2.9), pp. 42–43; Remark 2.2.3 and (2.2.10)–(2.2.12), p. 44.
