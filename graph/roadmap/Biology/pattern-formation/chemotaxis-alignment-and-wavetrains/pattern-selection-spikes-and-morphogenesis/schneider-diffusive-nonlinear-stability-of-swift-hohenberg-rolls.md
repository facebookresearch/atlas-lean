# Schneider's diffusive nonlinear stability theorem for spatially periodic Swift-Hohenberg patterns

Swift–Hohenberg rolls that are spectrally stable in the Eckhaus sense are nonlinearly stable against small localized perturbations, which decay diffusively like $t^{-1/2}$ in the sup norm.

Let $u_{\mathrm{per}}$ be a spatially periodic roll solution of $\partial_t u = -(1 + \partial_x^2)^2 u + \varepsilon^2 u - u^3$ on $\mathbb{R}$ that is spectrally stable in the sense of the Eckhaus page: the Bloch spectrum lies in $\operatorname{Re}\lambda < 0$ except for a single curve $\lambda(\ell) = -d\ell^2 + O(\ell^3)$, $d > 0$, through $0$ at Bloch wavenumber $\ell = 0$.

**Theorem (Schneider 1996).** Under the hypotheses above there exist $\delta, C > 0$ such that for every initial perturbation $v_0$ with $\lVert v_0 \rVert_{L^1} + \lVert v_0 \rVert_{H^2} \le \delta$ the solution with $u(0) = u_{\mathrm{per}} + v_0$ exists for all $t \ge 0$ and

$$
\sup_{x \in \mathbb{R}} \lvert u(t, x) - u_{\mathrm{per}}(x) \rvert \le C\delta (1 + t)^{-1/2} \qquad (t \ge 0) .
$$

Thus the perturbed solution converges uniformly to the roll itself; the decay is only algebraic because the critical phase mode behaves like a heat equation, and the nonlinear terms are irrelevant in the renormalization-group sense.

## Depends on

None.

## Proof depends on

- [Mielke's theorem on the Eckhaus stability band of Swift-Hohenberg roll solutions](mielke-eckhaus-stability-of-swift-hohenberg-rolls.md)
- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/heat-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bloch-wave transform and diffusive behaviour of the critical phase mode
2. Separation of critical and stable modes and estimates of the nonlinear terms
3. Renormalization-group iteration proving $t^{-1/2}$ decay

## Sources

- [G. Schneider, *Diffusive stability of spatial periodic solutions of the Swift-Hohenberg equation*, Comm. Math. Phys. 178 (1996), 679-702](https://doi.org/10.1007/BF02108820)
