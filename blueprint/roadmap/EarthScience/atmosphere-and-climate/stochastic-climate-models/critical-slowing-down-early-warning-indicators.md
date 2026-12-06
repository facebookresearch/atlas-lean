# Critical slowing down: variance and autocorrelation divergence near a climate fold

As a smoothly forced energy-balance climate state approaches a saddle-node bifurcation, its local restoring rate vanishes, causing the linearized stationary variance to diverge inversely with the damping rate and lag autocorrelation to approach one.

Let $C > 0$ and $\sigma > 0$, and consider a family of stable equilibria $T^*(Q)$ of a smooth [zero-dimensional Budyko–Sellers model](../budyko-sellers-energy-balance/zero-dimensional-budyko-sellers-model.md) approaching a nondegenerate [saddle-node bifurcation](../budyko-sellers-energy-balance/smooth-ebm-saddle-node-bifurcation.md) at $(T_c, Q_c)$ as $Q \to Q_c$ from the two-equilibrium side. Let $\mu(Q) = -F_T(T^*(Q), Q)/C > 0$ denote the local linearized relaxation rate, and let $(X_t^{(Q)})_{t \ge 0}$ be the stationary linearized anomaly solving $dX_t^{(Q)} = -\mu(Q) X_t^{(Q)}\,dt + (\sigma/C)\,dW_t$.

**Square-root vanishing of the restoring rate.** Along the stable branch near the fold, $\mu(Q) = c_0\sqrt{|Q - Q_c|}\,\bigl(1 + o(1)\bigr)$ as $Q \to Q_c$ for a constant $c_0 > 0$, so $\lim_{Q \to Q_c} \mu(Q) = 0^+$.

**Divergence of variance and lag autocorrelation.** For every fixed sampling lag $\Delta t > 0$, by the [Hasselmann red-noise autocovariance](hasselmann-red-noise-power-spectrum.md), the linearized stationary variance and lag-$\Delta t$ autocorrelation are

$$
\mathrm{Var}\!\left(X_t^{(Q)}\right) = \frac{\sigma^2}{2 C^2 \mu(Q)}, \qquad \rho_Q(\Delta t) = e^{-\mu(Q)\,\Delta t},
$$

which satisfy $\lim_{Q \to Q_c} \mathrm{Var}(X_t^{(Q)}) = +\infty$ (scaling as $|Q - Q_c|^{-1/2}$) and $\lim_{Q \to Q_c} \rho_Q(\Delta t) = 1^-$.

These limits characterize the local linearization before noise-induced escape across the shrinking barrier; in the full nonlinear stochastic system, finite-amplitude escape typically (with high probability) occurs before $Q$ reaches $Q_c$.

## Expansion

**The constant $c_0$, derived here.** Expanding $F$ to second order at the fold, as on the [saddle-node page](../budyko-sellers-energy-balance/smooth-ebm-saddle-node-bifurcation.md), gives $c_0 = C^{-1}\sqrt{2 Q_c\,|\alpha''(T_c)|\,(1 - \alpha(T_c))}$. The cited works state the generic square-root law, not this constant.

## Depends on

- [Lorentzian red-noise power spectrum of the Hasselmann model](hasselmann-red-noise-power-spectrum.md)
- [Saddle-node bifurcation criterion for smooth 0D energy-balance models](../budyko-sellers-energy-balance/smooth-ebm-saddle-node-bifurcation.md)

## Proof depends on

- [Lorentzian red-noise power spectrum of the Hasselmann model](hasselmann-red-noise-power-spectrum.md)
- [Saddle-node bifurcation criterion for smooth 0D energy-balance models](../budyko-sellers-energy-balance/smooth-ebm-saddle-node-bifurcation.md)

## Sources

- C. Kuehn, *A mathematical framework for critical transitions: Bifurcations, fast–slow systems and stochastic dynamics*, Physica D 240(12) (2011), 1020–1035, Section 3, [DOI:10.1016/j.physd.2011.02.012](https://doi.org/10.1016/j.physd.2011.02.012).
- M. Scheffer et al., *Early-warning signals for critical transitions*, Nature 461 (2009), 53–59, [DOI:10.1038/nature08227](https://doi.org/10.1038/nature08227).
