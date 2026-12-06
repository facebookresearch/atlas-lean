# Ergosurface and ergoregion of a Kerr black hole

**Theorem.** Outside the horizon of a Kerr black hole with $|a| \le M$, the Killing field $\partial_t$ is spacelike exactly in the ergoregion $r_+ < r < M + \sqrt{M^2 - a^2\cos^2\theta}$. For $a \neq 0$ its outer boundary, the ergosurface, touches the horizon only at the poles and is otherwise timelike, so it is not a horizon; for $a = 0$ the ergoregion is empty.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $|a| \le M$, exterior region $r > r_+$ as in [horizons and extremality](kerr-horizons-and-extremality.md), and $r_E(\theta) = M + \sqrt{M^2 - a^2\cos^2\theta}$.

1. On $r > r_+$, $g(\partial_t, \partial_t) = -(r^2 - 2Mr + a^2\cos^2\theta)/\Sigma$ is negative for $r > r_E(\theta)$, zero for $r = r_E(\theta)$, and positive for $r_+ < r < r_E(\theta)$.
2. $r_E(\theta) \ge r_+$ for all $\theta$, with equality exactly when $a \sin\theta = 0$; on the equator $r_E(\pi/2) = 2M$ for every $a$.
3. For $a \neq 0$ and $\theta \in (0, \pi)$ the ergosurface $S_E = \{r = r_E(\theta)\}$ is a smooth timelike hypersurface: its normal $dr - r_E'(\theta)\, d\theta$ has $g$-norm $(\Delta + r_E'(\theta)^2)/\Sigma > 0$. Causal curves cross it in both directions.
4. For $a = 0$, $g(\partial_t, \partial_t) = -(1 - 2M/r) < 0$ on all of $r > 2M$: the ergoregion is empty, and $r_E \equiv r_+ = 2M$, so the ergosurface is the horizon, a null hypersurface rather than a timelike one.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Expansion

The zeros of $r^2 - 2Mr + a^2\cos^2\theta$ are $M \pm \sqrt{M^2 - a^2\cos^2\theta}$, real because $|a\cos\theta| \le M$, and the smaller is at most $M \le r_+$, which gives part 1. Part 2: $r_E(\theta) - r_+ = \sqrt{M^2 - a^2\cos^2\theta} - \sqrt{M^2 - a^2} \ge 0$, with equality iff $a^2 \sin^2\theta = 0$. Part 3 uses $g^{rr} = \Delta/\Sigma$, $g^{\theta\theta} = 1/\Sigma$ and $\Delta > 0$ on $S_E$ off the axis when $a \neq 0$; $r_E$ is smooth on $(0, \pi)$ since $M^2 - a^2\cos^2\theta > 0$ there. Part 4 is the case $a = 0$ of part 1, where the norm in part 3 is $\Delta/\Sigma = 0$ on $r = 2M$. The contrast with the horizon is the point: on $S_E$ only the particular field $\partial_t$ becomes null, while the horizon is a null hypersurface that causal curves cross only inward. Because $\partial_t$ is spacelike there, some future-directed timelike momenta $p$ in the ergoregion have negative conserved Killing energy $-g(p, \partial_t)$, the kinematic basis of the Penrose process (Penrose and Floyd). The generic sign statement for a spacelike Killing vector is the lemma on [negative Killing energy](negative-killing-energy.md); this page supplies the Kerr region where it applies; observers there are dragged as on [frame dragging](kerr-frame-dragging.md).

## Sources

- R. H. Boyer and R. W. Lindquist, "Maximal analytic extension of the Kerr metric", Journal of Mathematical Physics 8 (1967), 265–281. https://doi.org/10.1063/1.1705193
- M. Visser, "The Kerr spacetime: a brief introduction", arXiv:0706.0622v3, §10 (“Ergospheres”), p. 30, Eqs. (136)–(141): the norm of $\partial_t$, the ergosurfaces $r_{E\pm}$ and their ordering against $r_\pm$. https://arxiv.org/abs/0706.0622v3
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Cambridge Part III (2024), §7.6, Eqs. (7.37)–(7.40): $g(\partial_t, \partial_t)$, the ergoregion, and the negative Killing energy behind the Penrose process.
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.3.3, Eq. (6.30): the ergosurface touches the horizon only at the poles.
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2, §4.3, Eq. (4.1) (the ergosurface $r = M + \sqrt{M^2 - a^2\cos^2\theta}$). https://doi.org/10.1088/0264-9381/32/12/124006
- R. Penrose and R. M. Floyd, "Extraction of rotational energy from a black hole", Nature Physical Science 229 (1971), 177–179. https://doi.org/10.1038/physci229177a0
