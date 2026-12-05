# Collapse to a unique globally stable equilibrium under constant albedo

Removing the ice-albedo feedback from the benchmark zero-dimensional Budyko–Sellers model by fixing constant albedo $\alpha(T) \equiv 0.3$ collapses the dynamics to a single globally exponentially stable warm equilibrium at $+19\,^\circ\mathrm{C}$ with no tipping or hysteresis.

Let $C > 0$, $Q > 0$, $A = 200\,\mathrm{W\,m^{-2}}$, and $B = 2\,\mathrm{W\,m^{-2}\,K^{-1}}$, and replace the temperature-dependent albedo in the [zero-dimensional Budyko–Sellers model](zero-dimensional-budyko-sellers-model.md) by the constant function $\alpha(T) \equiv \alpha_0 = 0.3$ for all $T \in \mathbb{R}$. Then the governing equation becomes the affine relaxation law

$$
C\,\frac{dT}{dt} = F_{\mathrm{const}}(T) := (0.7\,Q - 200) - 2T.
$$

**Unique equilibrium for all insolations.** For every $Q > 0$, $F_{\mathrm{const}}'(T) = -2 < 0$ everywhere on $\mathbb{R}$, so there is a unique equilibrium $T^*(Q) = (0.7\,Q - 200)/2$, which depends affinely and continuously on $Q$ with no fold bifurcations and no hysteresis.

**Global exponential convergence.** For every initial temperature $T(0) \in \mathbb{R}$ and all $t \ge 0$, the unique solution is

$$
T(t) = T^*(Q) + \bigl(T(0) - T^*(Q)\bigr)\exp\!\left(-\frac{2t}{C}\right),
$$

which converges exponentially to $T^*(Q)$ as $t \to \infty$ by the [explicit relaxation solution of the one-box energy balance](../two-box-climate-response/scalar-relaxation.md).

**Benchmark comparison.** At $Q = 340\,\mathrm{W\,m^{-2}}$, $F_{\mathrm{const}}(T) = 38 - 2T$ and $T^*(340) = +19\,^\circ\mathrm{C}$: removing the temperature dependence of $\alpha$ eliminates both the snowball state $T_s = -32\,^\circ\mathrm{C}$ and the unstable threshold $T_u = 130/31\,^\circ\mathrm{C}$ of the [benchmark piecewise-linear model](budyko-sellers-worked-equilibria-and-stability.md).

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Exact equilibria and stability of the benchmark 0D Budyko–Sellers model](budyko-sellers-worked-equilibria-and-stability.md)
- [Explicit relaxation solution of the one-box energy balance](../two-box-climate-response/scalar-relaxation.md)

## Proof depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Explicit relaxation solution of the one-box energy balance](../two-box-climate-response/scalar-relaxation.md)
- [Exact equilibria and stability of the benchmark 0D Budyko–Sellers model](budyko-sellers-worked-equilibria-and-stability.md)

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- H. Kaper and H. Engler, *Mathematics and Climate*, SIAM (2013), Chapter 3, [DOI:10.1137/1.9781611972610](https://doi.org/10.1137/1.9781611972610).
