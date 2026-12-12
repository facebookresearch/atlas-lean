# The minimal-polynomial degree from the exponent of an element

Let $L/K$ be a purely inseparable extension of fields. Write $q$ for the exponential characteristic of $K$: it is $1$ in characteristic zero and $p$ in characteristic $p>0$. For $a\in L$, let $e(a)$ be the least nonnegative integer $n$ such that $a^{q^n}$ lies in the image of $K$ in $L$. Then the minimal polynomial of $a$ over $K$ has degree

$$\deg \operatorname{minpoly}_K(a)=q^{e(a)}.$$

The element is algebraic, so this is the degree of a nonzero monic polynomial. For $a$ in the base field, including $a=0$, its exponent is zero and its minimal polynomial has degree one. The whole extension need not have finite degree or a uniform exponent.

## Sources

- Keith Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), Appendix B, Theorem B.3 and the proof of (1) ⇒ (2), p. 14, for the shape and degree of the minimal polynomial of a **non-base element in a finite purely inseparable extension of positive characteristic**. The formula using the least element exponent, without a finite-degree hypothesis, is the Mathlib result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.minpoly_natDegree_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Exponent.lean#L147 "IsPurelyInseparable.minpoly_natDegree_eq").
