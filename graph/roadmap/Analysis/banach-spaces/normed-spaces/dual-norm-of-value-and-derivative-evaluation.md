# Dual norm of value and derivative evaluation at one point

Fix $a\in[0,1]$. On the real or complex space $C^1([0,1])$ use the sum norm $N(f)=\|f\|_\infty+\|f^{\prime}\|_\infty$, with one-sided derivatives at the endpoints. For scalars $A,B$ in the same field, the linear functional $L(f)=Af(a)+Bf^{\prime}(a)$ has norm

$$
\|L\|=\max(|A|,|B|).
$$

Some $f$ with $N(f)=1$ attains this norm exactly when $|A|\ge |B|$. In particular, derivative evaluation alone has norm one but has no maximizing unit vector. With only the uniform norm on the same domain, $L$ is bounded if and only if $B=0$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- $C^1([0,1])$ with the norm $\|f\|_\infty+\|f'\|_\infty$ (one-sided derivatives at the endpoints), the domain of $L$.
- [Supremum norm of a continuous map on a compact space](two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md): the uniform norm for the last clause.

## Proof depends on

- [Normed vector space](normed-space.md): $N$ is a norm on $C^1([0,1])$.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the moduli of $f$ and $f'$ attain finite maxima on $[0,1]$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Value-and-derivative evaluation is bounded by the larger coefficient](evaluation-functionals-on-c1-functions/value-and-derivative-evaluation-bounded-by-the-larger-coefficient.md): gives $\|L\|\le\max(|A|,|B|)$, and $\|L\|\ge|A|$ with equality at the constant $1$ when $|A|\ge|B|$.
- [Sine functions with zero value and unit slope at a point](evaluation-functionals-on-c1-functions/sine-functions-with-zero-value-and-unit-slope.md): gives $\|L\|\ge|B|$, and, multiplied by $j$, unboundedness for the uniform norm when $B\ne0$.
- [Strict unit-sphere bound when the derivative coefficient dominates](evaluation-functionals-on-c1-functions/no-unit-maximizer-when-the-derivative-coefficient-dominates.md): rules out a maximizing unit vector when $|A|<|B|$.
- [Fréchet derivative of a sum](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md): with the next page, makes $f\mapsto f'(a)$ linear, also at the endpoints.
- [Fréchet derivative under a constant scalar action](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md): $(cf)'(a)=cf'(a)$ for a constant $c$.
- [The axioms of an absolute value](../../normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md): $|Af(a)|=|A||f(a)|$ for the bound by $|A|\,\|f\|_\infty$ when $B=0$.

## Expansion

- Check the two functionals against Victor Ivrii, *Partial Differential Equations*, §10.1.1, Example 10.1.1(a,d), printed p. 295, and the norm against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §0.5, example preceding Theorem 0.29, printed p. 28.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=305), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.1.1, Example 10.1.1(a,d), printed p. 295, for the functionals of evaluation at a point and of the derivative at a point.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=40), AMS Graduate Studies in Mathematics 157 (2014), §0.5, example preceding Theorem 0.29, printed p. 28, for the norm $\|f\|_\infty+\|f'\|_\infty$ on $C^1([0,1])$.

The main result is derived here.
