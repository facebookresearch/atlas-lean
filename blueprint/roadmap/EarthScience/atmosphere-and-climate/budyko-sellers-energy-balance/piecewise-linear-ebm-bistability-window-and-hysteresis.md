# Bistability window and hysteresis thresholds of the piecewise-linear 0D EBM

For the zero-dimensional Budyko–Sellers model with a piecewise-linear ice-albedo profile, bistability between warm and snowball equilibria occurs if and only if insolation lies strictly between two explicit corner thresholds $Q_{\mathrm{low}} < Q_{\mathrm{high}}$, creating an irreversible hysteresis loop.

Let $C > 0$, $Q > 0$, $A, B > 0$, $T_i < T_f$, and $0 \le \alpha_f < \alpha_i < 1$ with $A + B T_i > 0$, and let $\alpha(T)$ be the [piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md). Define the two corner insolation thresholds

$$
Q_{\mathrm{low}} = \frac{A + B T_f}{1 - \alpha_f}, \qquad Q_{\mathrm{high}} = \frac{A + B T_i}{1 - \alpha_i}.
$$

**Bistability characterization.** The model admits three distinct equilibria (stable snowball $T_s < T_i$, unstable intermediate $T_u \in (T_i, T_f)$, and stable warm $T_w > T_f$) if and only if $Q_{\mathrm{low}} < Q < Q_{\mathrm{high}}$. A nonempty bistability window therefore exists if and only if $Q_{\mathrm{low}} < Q_{\mathrm{high}}$.

**Hysteresis regime ($Q_{\mathrm{low}} < Q_{\mathrm{high}}$).** Assume $Q_{\mathrm{low}} < Q_{\mathrm{high}}$. For $Q < Q_{\mathrm{low}}$, the unique globally stable equilibrium is the snowball state $T_s(Q) = (Q(1 - \alpha_i) - A)/B < T_i$; for $Q > Q_{\mathrm{high}}$, the unique globally stable equilibrium is the warm state $T_w(Q) = (Q(1 - \alpha_f) - A)/B > T_f$. Consequently, quasistatically lowering $Q$ from above $Q_{\mathrm{high}}$ keeps the climate on the warm branch until $Q = Q_{\mathrm{low}}$, where $T_w$ meets $T_u$ at $T_f$ and collapses to $T_s(Q_{\mathrm{low}})$; raising $Q$ again retains the snowball state until $Q = Q_{\mathrm{high}} > Q_{\mathrm{low}}$, where $T_s$ meets $T_u$ at $T_i$ and jumps back to $T_w(Q_{\mathrm{high}})$.

**Monostable regime ($Q_{\mathrm{high}} < Q_{\mathrm{low}}$).** If $Q_{\mathrm{high}} < Q_{\mathrm{low}}$, then every $Q > 0$ admits a unique globally asymptotically stable equilibrium $T^*(Q)$, with $F(T) > 0$ for $T < T^*(Q)$ and $F(T) < 0$ for $T > T^*(Q)$ (specifically, $T^*(Q) < T_i$ for $Q < Q_{\mathrm{high}}$, $T^*(Q) \in [T_i, T_f]$ for $Q_{\mathrm{high}} \le Q \le Q_{\mathrm{low}}$ where $F$ is strictly decreasing on $\mathbb{R}$, and $T^*(Q) > T_f$ for $Q > Q_{\mathrm{low}}$), with no tipping or hysteresis.

**Degenerate boundary ($Q_{\mathrm{high}} = Q_{\mathrm{low}} = Q^*$).** If $Q_{\mathrm{high}} = Q_{\mathrm{low}} = Q^*$, then $Q^* s = B$; every $Q \neq Q^*$ has a unique globally stable equilibrium (snowball for $Q < Q^*$, warm for $Q > Q^*$), whereas at $Q = Q^*$ the flux vanishes identically on $[T_i, T_f]$, yielding a continuum of equilibria.

For the [benchmark parameters](budyko-sellers-worked-equilibria-and-stability.md) ($A = 200$, $B = 2$, $T_i = -10$, $T_f = 10$, $\alpha_i = 0.6$, $\alpha_f = 0.3$), the thresholds are $Q_{\mathrm{low}} = 2200/7 \approx 314.29\,\mathrm{W\,m^{-2}}$ and $Q_{\mathrm{high}} = 450\,\mathrm{W\,m^{-2}}$, strictly containing $Q = 340\,\mathrm{W\,m^{-2}}$.

## Depends on

- [Piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md)
- [Exact equilibria and stability of the benchmark 0D Budyko–Sellers model](budyko-sellers-worked-equilibria-and-stability.md)

## Proof depends on

- [Piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md)
- [Exact equilibria and stability of the benchmark 0D Budyko–Sellers model](budyko-sellers-worked-equilibria-and-stability.md)

## Sources

- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 2.4 (Sections 2.4.1–2.4.2), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
- H. Kaper and H. Engler, *Mathematics and Climate*, SIAM (2013), Chapter 3, [DOI:10.1137/1.9781611972610](https://doi.org/10.1137/1.9781611972610).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
