# Pointwise smooth majorants for extended-valued plurisubharmonic data

Suppose $U\subseteq\mathbb C^n$ is open and $f:U\to\mathbb R\cup\{-\infty\}$ is upper semicontinuous ($\{f<c\}$ is open for every real $c$) and subharmonic on each affine complex line where defined: for all $a,b\in\mathbb C^n$, the function $v(\xi)=f(a+b\xi)$ satisfies $v(\xi_0)\le\frac1{2\pi}\int_0^{2\pi}v(\xi_0+re^{i\theta})\,d\theta$ whenever the closed disc of radius $r$ about $\xi_0$ lies in $\{\xi:a+b\xi\in U\}$, the integral taking values in $[-\infty,\infty)$. Let $U_\varepsilon$ be the points at distance greater than $\varepsilon$ from the boundary (all of $U$ when $U=\mathbb C^n$). There exists a family $(f_\varepsilon)_{\varepsilon>0}$, each a smooth real-valued plurisubharmonic function on $U_\varepsilon$, such that

$$ f_\varepsilon(z)\ge f(z)\quad(z\in U_\varepsilon),\qquad \lim_{\varepsilon\downarrow0} f_\varepsilon(z)=f(z)\quad(z\in U). $$

For fixed $z$ the limit uses sufficiently small radii, for which $z\in U_\varepsilon$. At a point with $f(z)=-\infty$ this means the finite majorants eventually fall below each real threshold.

## Depends on

- [Mollifier Domain](../../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-domain.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/is-plurisubharmonic.md): the continuous real-valued line-test predicate describes only a special case; the input here may take the value $-\infty$.

## Proof depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): local neighborhoods for the approximation estimate.
- [Radial mollification gives a smooth plurisubharmonic majorant](radial-mollification-preserves-the-complex-line-submean-inequality.md): apply the locally bounded construction at scale $\varepsilon$ to $u=\max(f,-1/\varepsilon)$. This finite maximum is plurisubharmonic by the line test and is locally bounded because $f$ is locally bounded above. Thus $f_\varepsilon\ge u\ge f$.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): fix $z$ and a real $b>f(z)$. By upper semicontinuity $f<b$ in a neighborhood of $z$. For small $\varepsilon$ that neighborhood contains the sampled ball and $-1/\varepsilon<b$, so the normalized nonnegative average is at most $b$. Together with the lower bound this gives the limit, also when $f(z)=-\infty$.

## Expansion

Attach the finite-maximum result for upper-semicontinuous subharmonic functions in Proposition 2.4.7, applied on each complex line to the truncation on p. 86.

## Related topics

- [Smooth Approximation](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/smooth-approximation.md): the local Chern construction takes uniformly approximating smooth potentials as data; it is not the pointwise existence theorem for these upper-semicontinuous functions.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=85), version 4.5 (December 9, 2026), §2.4, Theorem 2.4.10, p. 85; lower truncation in its proof on p. 86, and the pointwise conclusion on p. 87. Proposition 2.4.7, p. 83, gives stability under finite maxima on a line. The proof on p. 87 refers to a limsup equality posed as an exercise in Exercise 2.4.9, p. 81; for the upper bound one needs only the upper-semicontinuity neighborhood property. See [pinned Mathlib, upper semicontinuity at a point of a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Defs.lean#L335-L339 "upperSemicontinuousWithinAt_iff").
