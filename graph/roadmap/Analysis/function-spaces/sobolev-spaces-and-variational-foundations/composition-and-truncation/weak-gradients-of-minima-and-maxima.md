# Weak gradients of minima and maxima

Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. If $u,v\in W^{1,p}(\Omega)$ are real-valued, then their pointwise minimum and maximum are in $W^{1,p}(\Omega)$. On $\{u>v\}$ their weak gradients are $\nabla v$ and $\nabla u$, respectively; on $\{u<v\}$ they are $\nabla u$ and $\nabla v$. On $\{u=v\}$, the two original weak gradients agree, and both the minimum and the maximum have that common gradient. All these gradient statements hold almost everywhere on their respective sets.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real functions with first weak derivatives in $L^p$ on the given open set.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): the gradient consists of the weak first partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): gradient identities disregard Lebesgue-null exceptional sets.

## Proof depends on

- [Weak gradients of the positive and negative parts](weak-gradients-of-the-positive-and-negative-parts.md): apply the absolute-value and zero-set formulas to $u-v$, including on the set where the two values coincide.
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md): differentiate the combinations $(u+v-|u-v|)/2$ and $(u+v+|u-v|)/2$ in the distributional sense.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=34), Department of Mathematics, Aalto University, 2026, §2.2, Remarks 2.4(3), printed p. 31.
