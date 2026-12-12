# Dual norm of value and derivative evaluation at one point

Fix $a\in[0,1]$. On the real or complex space $C^1([0,1])$ use the sum norm $N(f)=\|f\|_\infty+\|f^{\prime}\|_\infty$, with one-sided derivatives at the endpoints. For scalars $A,B$ in the same field, the linear functional $L(f)=Af(a)+Bf^{\prime}(a)$ has norm

$$
\|L\|=\max(|A|,|B|).
$$

Some $f$ with $N(f)=1$ attains this norm exactly when $|A|\ge |B|$. In particular, derivative evaluation alone has norm one but has no maximizing unit vector. With only the uniform norm on the same domain, $L$ is bounded if and only if $B=0$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): both the function and its derivative are continuous up to the ends of the interval.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): the dual norm is the supremum of $|L(f)|$ on the closed unit ball of the chosen domain norm.

## Proof depends on

- [Normed vector space](normed-space.md): linearity follows by linearity of evaluation and differentiation. The scalar triangle inequality gives $|L(f)|\le |A|\|f\|_\infty+|B|\|f^{\prime}\|_\infty\le\max(|A|,|B|)N(f)$. The constant function $1$ has norm one and gives $|L(1)|=|A|$. For $|A|<|B|$ the last bound is strict for every nonzero $f$ since then $\|f\|_\infty>0$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $j\ge1$ take $f_j(x)=\sin(j(x-a))/j$. Here $f_j(a)=0$ and $f_j^{\prime}(x)=\cos(j(x-a))$, so $f_j^{\prime}(a)=1$, even at either endpoint. Hence $1\le N(f_j)\le1+1/j$ and $|L(f_j)|=|B|$. Normalizing $f_j$ proves the other lower bound on the sum-norm unit ball. For the uniform norm, $f_j\to0$ while $L(f_j)=B$; if $B=0$ the uniform estimate is immediate.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=305), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.1.1, Example 10.1.1(a,d), printed p. 295. Linearity of the listed functionals is posed as an exercise in Exercise 10.1.1, p. 296.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=40), AMS Graduate Studies in Mathematics 157 (2014), §0.5, example preceding Theorem 0.29, printed p. 28, and Problem 0.29, p. 30, for the function-and-derivative norm and the oscillatory test for differentiation. The exact dual norm and its attainment criterion are deductions here for the linear combination; neither text states them.
