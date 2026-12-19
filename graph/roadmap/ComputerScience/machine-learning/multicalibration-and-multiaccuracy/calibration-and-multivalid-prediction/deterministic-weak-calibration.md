# Deterministic weak calibration and convergence to Nash equilibrium

Weak calibration, tested only by continuous functions of the forecast, is achievable by deterministic forecasters; in a finite game, a public weakly calibrated forecast with randomized rounding stays on average close to the approximate Nash equilibria.

Let $\Delta$ be a simplex of outcome distributions. A forecaster issues $p_t \in \Delta$ before observing $y_t$ (a vertex of $\Delta$). It is uniformly weakly calibrated if for every continuous $w : \Delta \to \mathbb{R}$, $\frac1T\sum_{t \le T}w(p_t)(y_t - p_t) \to 0$ uniformly over outcome sequences.

**Theorem (Kakade-Foster).** (i) There is a deterministic uniformly weakly calibrated forecaster. (ii) Consider a finite normal-form game and a public forecast $f_t$ of the joint play, produced by such a forecaster combined with the source's randomized rounding over a triangulation of mesh small relative to $\varepsilon > 0$; each player plays a best response to the marginal of the rounded forecast over the other players' actions, with ties broken by a deterministic stationary rule (a fixed function of the rounded forecast). Then, almost surely, $\frac1T\sum_{t \le T}\operatorname{dist}(f_t, \mathrm{NE}_\varepsilon) \to 0$, where $\mathrm{NE}_\varepsilon$ is the set of $\varepsilon$-Nash equilibria (product distributions), and the distance of the empirical distribution of joint play to the convex hull of $\mathrm{NE}_\varepsilon$ tends to $0$. (iii) Refining the triangulation sufficiently slowly over time yields $\frac1T\sum_t\operatorname{dist}(f_t, \mathrm{NE}) \to 0$ for the set $\mathrm{NE}$ of Nash equilibria. Realized pure plays need not be close to any equilibrium (in matching pennies no pure profile is an approximate equilibrium).

## Expansion

For (i), weak calibration against continuous tests reduces, by a partition of unity over a finite triangulation, to calibration against finitely many Lipschitz tests, which a deterministic forecaster achieves by a fixed-point (minimax) argument at each round. For (ii), randomized rounding of the forecast to a vertex of the triangulation makes the forecast distribution close to a product of marginals at which all players best respond; calibration then implies that the empirical joint law is close to mixtures of such approximate equilibria. A good expansion adds pages for weak calibration, the triangulation rounding and the convex-hull convergence argument.

## Depends on

- [Deterministic forecasters have calibration error at least 1/4 against an adaptive adversary](../../online-learning-and-boosting/games-approachability-and-calibration/deterministic-calibration-impossibility.md)

## Proof depends on

- [Von Neumann's minimax theorem from coupled multiplicative-weights self-play](../../online-learning-and-boosting/games-approachability-and-calibration/minimax-theorem-via-no-regret-dynamics.md)
- [Smooth calibration error and interval calibration error](../../calibration-distance-and-sequential-calibration/smooth-calibration-error.md)

## Sources

- Sham M. Kakade, Dean P. Foster, *Deterministic calibration and Nash equilibrium*, Journal of Computer and System Sciences 74(1) (2008), Theorems 1 and 2 and the corollary on refining the grid. <https://doi.org/10.1016/j.jcss.2007.04.017>
