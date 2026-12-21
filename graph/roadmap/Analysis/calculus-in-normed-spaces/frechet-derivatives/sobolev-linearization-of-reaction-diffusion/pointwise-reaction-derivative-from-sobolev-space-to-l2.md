# Pointwise reaction derivative from Sobolev space to L²

Let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary (a bounded open interval in dimension one), $m\ge1$, and let $f:\mathbb R^m\to\mathbb R^m$ be twice continuously differentiable. Write $H^k(\Omega;\mathbb R^m)$ for fields whose components and weak derivatives through order $k$ are square integrable. For an integer $k>n/2$, the map

$$
N_f:H^k(\Omega;\mathbb R^m)\longrightarrow L^2(\Omega;\mathbb R^m),\qquad N_f(u)=f\circ u,
$$

is Fréchet differentiable at each $u$. Its derivative sends $v$ to the field $x\mapsto Df(u(x))v(x)$, where $Df$ is the matrix of the ordinary derivative of $f$.

## Depends on

- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): apply the continuous embedding to each component. When $\|v\|_{H^k}\le1$, the values of $u$ and $u+v$ lie in one fixed bounded box. This also makes $f(u)$ square integrable on the finite-volume domain.
- [Remainder bound from a second-derivative bound on a box](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/small-signal-remainder-le-of-hessian-bou.md): bound the Hessian of each component of $f$ on that compact box. The first-order Taylor remainder is bounded pointwise by a constant times $|v|^2$; equivalence of the finite-dimensional norms only changes the constant.
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md): the $L^2$ norm of the remainder is consequently bounded by a constant times $\|v\|_\infty\|v\|_2$, hence by a constant times $\|v\|_{H^k}^2$. The coefficient matrix $Df(u)$ is bounded on the same box, so the proposed multiplication derivative is bounded into $L^2$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=30), §13.6, Lemma 13.33 and its proof, printed p. 407, in the integer-order case and on a smooth bounded domain.

## Related topics

- [The reaction term inherits the Hölder remainder of the kinetics](../../../partial-differential-equations/nonlinear-turing-instability/norm-nemytskii-sub-le.md): a supremum-norm remainder estimate for two-component fields about a constant state, not this Sobolev derivative at a variable field.
