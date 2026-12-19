# Taking one coordinate outside a torus integral

Let $E$ be a complex normed vector space. For an integer $m\ge0$, $c\in\mathbb C^m$ and $r\in\mathbb R^m$, put $z_j(\theta)=c_j+r_j e^{i\theta_j}$. For $F:\mathbb C^m\to E$ write

$$
I(F;c,r)=\int_{[0,2\pi]^m}\left(\prod_{j=1}^m i r_j e^{i\theta_j}\right)F(z(\theta))\,d\theta.
$$

Use Lebesgue measure on the angle box, with unit mass on the singleton in dimension zero and empty product $1$. Use Bochner integrals, set to zero if the integrand is not integrable or $E$ is incomplete. Radii may be negative or zero.

Suppose $m\ge1$ and $\theta\mapsto F(z(\theta))$ is integrable on that box. Fix $j\in\{1,\ldots,m\}$. Write $c',r'$ for the vectors with entry $j$ deleted, keeping the other entries in order. Let $F_x$ insert $x$ at position $j$ into its argument before applying $F$. Then, with $\gamma(t)=c_j+r_j e^{it}$,

$$
I(F;c,r)=\int_0^{2\pi}\gamma'(t) I(F_{\gamma(t)};c',r')\,dt.
$$

## Sources

- Pinned Mathlib: [pulling out a coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L213-L235 "torusIntegral_succAbove"), [torus parametrization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L82), [integrability hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L100-L101), [torus integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L142-L143) and [dimension zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L189-L193).
- Pinned Mathlib: [parametrized circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/CircleMap.lean#L31), [circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433-L434) and [Bochner integral conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L216).
