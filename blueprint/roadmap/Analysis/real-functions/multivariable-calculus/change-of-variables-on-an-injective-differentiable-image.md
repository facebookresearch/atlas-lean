# Change of variables on an injective differentiable image

Let $E$ be a finite-dimensional real normed vector space with its Borel measurable structure and an additive Haar measure $\mu$. Let $S\subseteq E$ be measurable and let $f:E\to E$ be injective on $S$. Suppose that for every $x\in S$ a continuous linear map $L_x:E\to E$ is a Fréchet derivative of $f$ **within $S$** at $x$. For every function $g:E\to F$ into a real normed vector space,

$$\int_{f(S)}g(y)\,d\mu(y)=\int_S |\det L_x|\,g(f(x))\,d\mu(x).$$

Multiplication on the right is scalar multiplication in $F$. The integrals use the total Bochner convention (zero when not integrable, or when $F$ is not complete). No global inverse for $f$, global differentiability, invertibility of $L_x$ or extra integrability assumption on $g$ is imposed here.

## Sources

- [Mathlib, `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Jacobian.lean#L1211-L1224), for the stated measurable-set formula.
- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.2. On overlapping charts the ordinary Jacobian factor combines with the sign of the coordinate orientation; see also [the differential-geometry roadmap, §5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1695-L1734). That application is a special case, not the full Haar-measure theorem.
