# Ergosurface and ergoregion of a Kerr black hole

**Theorem.** Outside the event horizon of a Kerr black hole with $0 < |a| \le M$, the stationary Killing field $\partial_t$ is spacelike exactly in the ergoregion $r_+ < r < M + \sqrt{M^2 - a^2\cos^2\theta}$. Its outer boundary, the ergosurface, touches the horizon only at the poles and elsewhere is a timelike hypersurface, so it is not a horizon.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $0 < |a| \le M$, exterior region $r > r_+$ as in [horizons and extremality](kerr-horizons-and-extremality.md), and $r_E(\theta) = M + \sqrt{M^2 - a^2\cos^2\theta}$.

1. On $r > r_+$, $g(\partial_t, \partial_t) = -(r^2 - 2Mr + a^2\cos^2\theta)/\Sigma$ is negative for $r > r_E(\theta)$, zero for $r = r_E(\theta)$, and positive for $r_+ < r < r_E(\theta)$.
2. $r_E(\theta) \ge r_+$ for all $\theta$, with equality exactly when $\sin\theta = 0$; on the equator $r_E(\pi/2) = 2M$ for every $a$.
3. For $\theta \in (0, \pi)$ the ergosurface $S_E = \{r = r_E(\theta)\}$ is a smooth timelike hypersurface: its normal $dr - r_E'(\theta)\, d\theta$ has $g$-norm $(\Delta + r_E'(\theta)^2)/\Sigma > 0$. Causal curves cross it in both directions.
4. For $a = 0$ the ergoregion is empty and the ergosurface coincides with the horizon $r = 2M$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Expansion

The zeros of $r^2 - 2Mr + a^2\cos^2\theta$ are $M \pm \sqrt{M^2 - a^2\cos^2\theta}$, real because $|a\cos\theta| \le M$, and the smaller is at most $M \le r_+$, which gives part 1. Part 2: $r_E(\theta) - r_+ = \sqrt{M^2 - a^2\cos^2\theta} - \sqrt{M^2 - a^2} \ge 0$, with equality iff $a^2 \sin^2\theta = 0$. Part 3 uses $g^{rr} = \Delta/\Sigma$, $g^{\theta\theta} = 1/\Sigma$ and $\Delta > 0$ on $S_E$ off the axis; $r_E$ is smooth on $(0, \pi)$ since $M^2 - a^2\cos^2\theta > 0$ there. The contrast with the horizon is the point: on $S_E$ only the particular field $\partial_t$ becomes null, while the horizon is a null hypersurface that causal curves cross only inward. In the ergoregion a timelike momentum can have negative conserved Killing energy $-g(p, \partial_t)$, the kinematics of the Penrose process, which a separate page on negative Killing energy states; observers there are dragged as on [frame dragging](kerr-frame-dragging.md).

## Sources

- R. H. Boyer and R. W. Lindquist, "Maximal analytic extension of the Kerr metric", Journal of Mathematical Physics 8 (1967), 265–281. https://doi.org/10.1063/1.1705193
- M. Visser, "The Kerr spacetime: a brief introduction", arXiv:0706.0622v3. https://arxiv.org/abs/0706.0622v3
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2. https://doi.org/10.1088/0264-9381/32/12/124006
