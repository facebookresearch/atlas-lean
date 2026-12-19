# First integrals from a vanishing Lie derivative

Let $M\subseteq\mathbb R^n$ be open, let $f:M\to\mathbb R^n$ be a $C^1$ vector field and let $L:M\to\mathbb R$ be continuously differentiable. Suppose the Lie derivative of $L$ along $f$ vanishes, that is,

$$D L(x)[f(x)]=0\qquad(x\in M).$$

Then $L$ is constant along each solution of $x'=f(x)$: for any two times $s,t$ in the solution interval, $L(x(s))=L(x(t))$.

## Depends on

- [Classical solution of a first-order initial value problem](../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md): the right-hand side here is autonomous.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): differentiate $L\circ x$.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): compare two values on the solution interval.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=213), Graduate Studies in Mathematics 140, AMS, 2012, author’s preliminary version, §6.6, p. 202, equations (6.40) and (6.41) and the statement about constants of motion immediately following (6.41); §6.2, pp. 188 to 189, equation (6.7) and the autonomous flow hypotheses.
