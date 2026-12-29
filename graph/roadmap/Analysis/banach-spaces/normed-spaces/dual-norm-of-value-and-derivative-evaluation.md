# Dual norm of value and derivative evaluation at one point

Fix $a\in[0,1]$. On the real or complex space $C^1([0,1])$ use the sum norm $N(f)=\|f\|_\infty+\|f^{\prime}\|_\infty$, with one-sided derivatives at the endpoints. For scalars $A,B$ in the same field, the linear functional $L(f)=Af(a)+Bf^{\prime}(a)$ has norm

$$
\|L\|=\max(|A|,|B|).
$$

Some $f$ with $N(f)=1$ attains this norm exactly when $|A|\ge |B|$. In particular, derivative evaluation alone has norm one but has no maximizing unit vector. With only the uniform norm on the same domain, $L$ is bounded if and only if $B=0$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Normed vector space](normed-space.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

A good expansion links:

- a page for $C^1([0,1])$ with the norm $\|f\|_\infty+\|f'\|_\infty$ as a [normed vector space](normed-space.md) (Teschl, §0.5, example preceding Theorem 0.29);
- the bound $|L(f)|\le\max(|A|,|B|)\,N(f)$, with equality at the constant function $1$ when $|A|\ge|B|$;
- the test functions $\sin(j(x-a))/j$, with value $0$ and derivative $1$ at $a$, giving $\|L\|\ge|B|$ and, multiplied by $j$, unboundedness for the uniform norm when $B\ne0$;
- the strict inequality $|L(f)|<|B|$ for every $f$ with $N(f)=1$ when $|A|<|B|$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=305), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.1.1, Example 10.1.1(a,d), printed p. 295, for the functionals of evaluation at a point and of the derivative at a point.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=40), AMS Graduate Studies in Mathematics 157 (2014), §0.5, example preceding Theorem 0.29, printed p. 28, for the norm $\|f\|_\infty+\|f'\|_\infty$ on $C^1([0,1])$.

The main result is derived here.
