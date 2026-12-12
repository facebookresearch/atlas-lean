# Differentiation under two domain norms

Let $D:C^1([0,1])\to C([0,1])$ send $f$ to its first derivative, with the uniform norm on the target. If the domain carries the norm $\|f\|_{\infty,1}=\|f\|_\infty+\|f'\|_\infty$, then $D$ is bounded and $\|Df\|_\infty\le\|f\|_{\infty,1}$.

If instead the domain is given the uniform norm inherited from $C([0,1])$, then $D$ is a densely defined **unbounded** linear operator. For $n\ge1$, the functions $f_n(x)=\sin(n\pi x)$ satisfy

$$\|f_n\|_\infty=1,\qquad \|Df_n\|_\infty=n\pi.$$

Only the domain norm changes; the differentiation rule, its domain as a set, and the target norm are the same.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use continuously differentiable functions up to the ends, with one-sided derivatives at zero and one.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): boundedness asks for a single bound on the output norm in terms of the chosen input norm.
- [Domination by a stronger norm](two-norms-on-continuous-functions/comparison-by-a-stronger-norm.md): the norm recording both the function and its derivative dominates the uniform norm.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the real one-variable chain rule to obtain $f_n^{\prime}(x)=n\pi\cos(n\pi x)$. The amplitude of $f_n$ is attained at $x=1/(2n)$ and that of its derivative at zero, so no uniform input-norm estimate can hold.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): polynomials on the closed unit interval form a unital conjugation-stable point-separating algebra and are continuously differentiable. Thus the domain is dense in the uniform norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=40), AMS Graduate Studies in Mathematics 157 (2014), §0.5, worked example on printed p. 28 between Theorems 0.28 and 0.29, including the two choices of norm, the sine witnesses and the density argument.
- Pinned mathlib4: [`Real.hasDerivAt_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331-L333) supplies the scalar sine derivative used by the chain rule; it is not a statement about the norm of this operator.
