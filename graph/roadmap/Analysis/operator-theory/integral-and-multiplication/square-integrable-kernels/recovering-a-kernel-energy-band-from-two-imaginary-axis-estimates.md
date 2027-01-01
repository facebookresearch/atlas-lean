# Recovering a kernel energy band from two imaginary-axis estimates

Let $(X,\mu)$ be a $\sigma$-finite measure space with $H=L^2(X,\mu;\mathbb C)$ separable. Let $a:X\to\mathbb R$ be measurable, not necessarily bounded. For $t\in\mathbb R$ let $U(t)$ act on $H$ by multiplication by $e^{-ita(x)}$.

For a nonzero kernel $K\in L^2(X\times X,\mu\otimes\mu;\mathbb C)$, write $T_K$ for the operator given by $(T_K f)(x)=\int_X K(x,y)f(y)\,d\mu(y)$ almost everywhere. Set

$$
\Delta(x,y)=a(x)-a(y),\qquad d\nu(x,y)=|K(x,y)|^2\,d(\mu\otimes\mu)(x,y).
$$

Suppose $F$ maps $\mathbb C$ to the Hilbert–Schmidt operators on $H$, is complex differentiable everywhere in the Hilbert–Schmidt norm, and satisfies $F(t)=U(t)T_KU(-t)$ for all real $t$. Let $\alpha\le\beta$ be real numbers. If some finite constant $C$ satisfies

$$
\|F(is)\|_{\mathrm{HS}}\le C e^{\beta s},\qquad
\|F(-is)\|_{\mathrm{HS}}\le C e^{-\alpha s}\qquad(s\ge 0),
$$

then $\alpha\le\Delta\le\beta$ almost everywhere with respect to $\nu$. This imposes no restriction on the energy difference where the kernel vanishes.

## Depends on

- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md)
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), over $\mathbb C$.

## Proof depends on

- [Hilbert–Schmidt kernel criterion on a separable $L^2$ space](hilbert-schmidt-kernel-criterion.md), for the inverse kernel isometry.
- [Norm of an L² multiplication operator with measurable multiplier](../multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md), for restriction to bounded energy differences.
- [A dominated series of holomorphic functions is holomorphic](../../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md), applied after composition with a continuous complex-linear functional.
- [Topological coannihilator of the whole dual](../../../banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-coannihilator-top.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, (6.11), printed p. 163 (not read; unverified), for the convention defining the integral operator $T_K$ of a kernel $K$.
- The implication from imaginary-axis bounds to an energy band is derived here.
