# Radial mollification gives a smooth plurisubharmonic majorant

Let $U\subseteq\mathbb C^n$ be open and $u:U\to\mathbb R$ locally bounded and plurisubharmonic. Here plurisubharmonic means upper semicontinuous ($\{u<c\}$ is open for every real $c$) and subharmonic on every affine complex line where defined: for all $a,b\in\mathbb C^n$, the function $v(\xi)=u(a+b\xi)$ on $\{\xi\in\mathbb C:a+b\xi\in U\}$ satisfies $v(\xi_0)\le\frac1{2\pi}\int_0^{2\pi}v(\xi_0+re^{i\theta})\,d\theta$ whenever the closed disc of radius $r$ about $\xi_0$ lies in that set. For $\varepsilon>0$ put $U_\varepsilon=\{z\in U:\operatorname{dist}(z,\partial U)>\varepsilon\}$, with $U_\varepsilon=U$ when $U=\mathbb C^n$.

Let $\eta$ be the standard nonnegative radial Friedrichs mollifier of mass one in $\mathbb R^{2n}$, and let $\eta_\varepsilon(w)=\varepsilon^{-2n}\eta(w/\varepsilon)$. With $dV$ denoting ordinary volume in $\mathbb C^n$, define

$$u_\varepsilon(z)=\int_{|w|<\varepsilon} u(z-w)\,\eta_\varepsilon(w)\,dV(w),\qquad z\in U_\varepsilon.$$

Then $u_\varepsilon$ is smooth and plurisubharmonic on $U_\varepsilon$, and $u_\varepsilon(z)\ge u(z)$ there. The assertion of majorization is at each point, not just almost everywhere.

## Depends on

- [Mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Mollifier Domain](../../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-domain.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/not-yet-classified/hermitian-local-chern-models/is-plurisubharmonic.md): the finite continuous case of the complex-line test; the input here is only assumed upper semicontinuous and locally bounded.

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): in real dimension $2n$ the kernel is smooth, supported in the closed $\varepsilon$-ball and has integral one. Near any fixed $z\in U_\varepsilon$ only a compact subset of $U$ is sampled. In the form with kernel $\eta_\varepsilon(z-w)$, differentiating the kernel gives smoothness without differentiating $u$.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): average the convolution on a closed line-disc lying in $U_\varepsilon$. Each translated disc lies in $U$ for $|w|\le\varepsilon$; local boundedness on the resulting compact set permits exchanging the volume and angular integrals. The circle submean inequality and the nonnegative kernel then give the same inequality for $u_\varepsilon$.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for majorization use polar coordinates in each complex coordinate of $w$. At fixed radii with $\sum_j r_j^2<\varepsilon^2$, the radial kernel is independent of all angles. Apply the circle submean inequality to one coordinate at a time to bound the normalized torus mean below by $u(z)$. Integration in the radii with nonnegative weight and total mass one gives the stated bound.

## Expansion

Attach the circle submean characterization for upper-semicontinuous line restrictions on open sets in Proposition 2.4.3(ii), whose proof details are posed as an exercise in Exercise 2.4.8.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=85), version 4.5 (December 9, 2026), §2.4, locally bounded case in the proof of Theorem 2.4.10, pp. 85–87; the line and circle tests are Definition 2.4.8, pp. 83–84, and Proposition 2.4.3(ii), p. 81. Smoothness of the specific bump is posed as an exercise in Exercise 2.4.25, p. 88; see also the smooth one-variable cutoff in Appendix E.3, p. 234. For the convolution step see [pinned Mathlib, smooth convolution with a compactly supported factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Convolution.lean#L427-L432 "HasCompactSupport.contDiff_convolution_left"); for the coordinate change see [product polar coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L278-L285 "Complex.integral_comp_pi_polarCoord_symm").
