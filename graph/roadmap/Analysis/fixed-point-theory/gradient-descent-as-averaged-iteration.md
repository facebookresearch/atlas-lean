# Convergence of gradient descent by averaged iteration

Let $f:\mathbb R^n\to\mathbb R$ be closed, proper, convex and differentiable,
with a global minimizer. Here closed means lower semicontinuous, and
proper means finite somewhere and never $-\infty$. Suppose that for some $L>0$,

$$
\|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|\qquad(x,y\in\mathbb R^n)
$$

in the Euclidean norm. For any fixed $0<\alpha<2/L$ and any $x_0\in\mathbb R^n$,
the iterates $x_{k+1}=x_k-\alpha\nabla f(x_k)$ converge to some global minimizer
of $f$. Moreover $\|\nabla f(x_k)\|^2=O(1/k)$: for some constant $M\ge0$ this
squared norm is at most $M/k$ for all sufficiently large positive integers $k$.

## Depends on

- [Gradient descent with a step schedule](../convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-trajectory.md)
- [The class of smooth strongly convex functions](../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Proof depends on

- [Optimality criterion for convex problems](../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [Baillon–Haddad theorem](../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/function-and-operator-interpolation/baillon-haddad-equivalence.md)
- [Firmly nonexpansive and averaged operators](../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators.md)
- [Convergence and residual bound for averaged iteration](averaged-iteration-convergence.md)

## Sources

- E. K. Ryu and W. Yin, [*Large-Scale Convex Optimization: Algorithms and Analyses via Monotone Operators*](https://large-scale-book.mathopt.com/LSCOMO.pdf), Cambridge University Press, 2022, authors’ PDF compiled 20 April 2023, pp. 6 and 12 (closed proper convex functions and smoothness), §2.4.3, p. 38, through (2.5) (gradient descent and rate), using Theorem 1, pp. 35–37.
