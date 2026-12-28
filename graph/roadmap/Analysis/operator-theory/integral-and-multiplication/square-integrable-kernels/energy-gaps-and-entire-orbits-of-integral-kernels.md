# Energy differences determine the exponential type of a conjugated integral kernel

Let $(X,\mu)$ be a $\sigma$-finite measure space with separable $L^2(X,\mu;\mathbb C)$. Let $a:X\to\mathbb R$ be measurable, not necessarily bounded. For real $t$ let $U(t)$ multiply by $e^{-ita(x)}$. Fix a nonzero square-integrable kernel $K(x,y)$, let $T_K$ be its integral operator, and set $\Delta(x,y)=a(x)-a(y)$. Given real $\alpha\le\beta$, the following conditions are equivalent:

1. $\alpha\le\Delta\le\beta$ almost everywhere for the finite measure $d\nu=|K(x,y)|^2\,d(\mu\otimes\mu)$.
2. $U(t)T_K U(-t)$ extends to an entire function $F$ with values in the Hilbert–Schmidt operators, holomorphic in their norm. Some constant $C<\infty$ satisfies both $\|F(is)\|_{\rm HS}\le C e^{\beta s}$ and $\|F(-is)\|_{\rm HS}\le C e^{-\alpha s}$ for every $s\ge0$.

Under these conditions the extension is unique. On the whole lines $t\pm is$ the same bounds hold with the optimal common prefactor $C=\|K\|_2$. The actual edges of the smallest admissible interval are recovered from the two limits

$$
 \lim_{s\to\infty}\frac{\log\|F(is)\|_{\rm HS}}s=\operatorname*{ess\,sup}_{\nu}\Delta,\qquad
 \lim_{s\to\infty}\frac{\log\|F(-is)\|_{\rm HS}}s=-\operatorname*{ess\,inf}_{\nu}\Delta.
$$

It is the energy difference on the part of $X\times X$ carrying the kernel, not the overall spread of $a$ on $X$, that sets the two rates.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $K$ is a class in $L^2(X\times X,\mu\otimes\mu)$, with norm $\|K\|_2$.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the integral operator $T_K$, the Hilbert–Schmidt operators and their norm.
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md): the multiplication operators $U(t)$ by $e^{-ita(x)}$.

## Proof depends on

- [Norm of an L² multiplication operator with measurable multiplier](../multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Topological coannihilator of the whole dual](../../../banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-coannihilator-top.md)

## Expansion

A good expansion links:

- Conjugating an integral operator by multiplication operators multiplies its kernel: $U(t)T_KU(-t)=T_{e^{-it\Delta}K}$ (no page yet), with [Operators determined by square-integrable kernels](operators-and-kernel-norms.md) for $\|T_L\|_{\rm HS}=\|L\|_2$.
- Entire functions with values in a Hilbert space, and their uniqueness from values on the real line (no page yet), extending [the identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md).
- The kernel orbit $z\mapsto e^{-iz\Delta}K$ is an entire $L^2$-valued function when $K$ vanishes where $|\Delta|$ is large, with $\|e^{-i(t+is)\Delta}K\|_2^2=\int e^{2s\Delta}\,d\nu$ (no page yet).
- The exponential growth rate of a Laplace transform of a finite measure: $\lim_{s\to\infty}\frac1{2s}\log\int e^{2s\Delta}\,d\nu=\operatorname{ess\,sup}_\nu\Delta$ (no page yet).
- [Norm of an L² multiplication operator with measurable multiplier](../multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, (6.11), printed p. 163, for the convention defining the integral operator $T_K$ of a kernel $K$. The main result is derived here.
