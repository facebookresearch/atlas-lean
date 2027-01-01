# Integer-order Bessel functions of the first kind are entire

For a nonnegative integer $m$ and $z\in\mathbb C$, write

$$
J_m(z)=\sum_{k=0}^\infty \frac{(-1)^k}{k!\,(k+m)!}\left(\frac z2\right)^{2k+m},
$$

with $0^0=1$. For $m>0$ put $J_{-m}(z)=(-1)^m J_m(z)$.

For every integer $n$ and every $z_0\in\mathbb C$, the Bessel function of the first kind $z\mapsto J_n(z)$ is complex analytic at $z_0$, including at $z_0=0$.

## Sources

- Mathlib, [`Complex.analyticAt_besselJ_int`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean#L103-L111), with the [first-kind function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean#L49-L57), its [series coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/RegularizedHypergeometric.lean#L65-L67) and the [negative-order identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean#L80-L96).
