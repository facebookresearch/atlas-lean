# Dilation forces the exponent in a homogeneous Sobolev inequality

Let $n\ge2$ and let $p,q$ be real exponents with $1\le p<n$ and $1\le q<\infty$. Suppose there is one constant $0<C<\infty$ such that every real $u\in C_c^\infty(\mathbb R^n)$ satisfies

$$
\|u\|_{L^q(\mathbb R^n)}\le C\,\|\nabla u\|_{L^p(\mathbb R^n)}.
$$

Then $1/q=1/p-1/n$, or equivalently $q=np/(n-p)$. Both norms use Lebesgue measure, and the gradient norm uses its Euclidean length. The same $C$ must work regardless of the size of the support. This is a necessary condition; it does not prove the inequality at that exponent.

## Depends on

- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Gradient](../../real-functions/multivariable-calculus/gradient/README.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof sketch

Fix a nonzero smooth compactly supported $u$. Its $L^q$ norm is positive because continuity makes $|u|$ bounded away from zero on some open ball. For every $\lambda>0$, the test $u_\lambda(x)=u(\lambda x)$ is still smooth and compactly supported. Its gradient is $\lambda(\nabla u)(\lambda x)$. Substitution of $y=\lambda x$ gives

$$
\|u_\lambda\|_q=\lambda^{-n/q}\|u\|_q,\qquad
\|\nabla u_\lambda\|_p=\lambda^{1-n/p}\|\nabla u\|_p.
$$

The assumed bound, applied to every $u_\lambda$, therefore yields $\|u\|_q\le C\lambda^{1-n/p+n/q}\|\nabla u\|_p$ for every $\lambda>0$. A positive exponent would send the right-hand side to zero as $\lambda\downarrow0$; a negative exponent would do so as $\lambda\to\infty$. Both contradict the fixed positive left-hand side, so the exponent is zero.

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): one choice of a nonzero smooth compactly supported test.
- [The chain rule for gradients](../../real-functions/multivariable-calculus/gradient/gradient-comp.md): the derivative of the dilation is the scalar $\lambda$ times the identity.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): Lebesgue volume acquires the factor $\lambda^{-n}$ under the substitution $y=\lambda x$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [Chapter 3, (3.1) and its dilation calculation, p. 61](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=64); [conclusion on the only possible exponent, p. 62](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=65).

## Related topics

- [Gagliardo–Nirenberg–Sobolev inequality](gagliardo-nirenberg-sobolev-inequality.md): the sufficient inequality at the prescribed exponent.
