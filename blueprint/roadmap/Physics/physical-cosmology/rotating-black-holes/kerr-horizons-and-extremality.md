# Horizons and extremality of the Kerr metric

**Theorem.** For the Kerr metric with $M > 0$, the function $\Delta = r^2 - 2Mr + a^2$ has real zeros $r_\pm = M \pm \sqrt{M^2 - a^2}$ exactly when $|a| \le M$. For $a \neq 0$ both hypersurfaces $r = r_\pm$ are null, for $a = 0$ only $r_+ = 2M$ is; they merge at $r = M$ when $|a| = M$, and there is no horizon when $|a| > M$.

Setting: the Kerr metric and conventions of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md).

1. If $|a| < M$, $\Delta$ has two distinct zeros $r_{-} < r_{+}$, with $0 \le r_{-} < M < r_{+} \le 2M$ and $r_- = 0$ only for $a = 0$. If $|a| = M$ (extremal), $\Delta = (r - M)^2$ has the double zero $r = M$. If $|a| > M$, $\Delta > 0$ for every real $r$.
2. For a constant $c \neq 0$ with $\Delta(c) \neq 0$, the hypersurface $\{r = c\}$ of the Boyer–Lindquist chart is timelike if $\Delta(c) > 0$ and spacelike if $\Delta(c) < 0$; so for $|a| < M$ the differential $dr$ is timelike in $r_- < r < r_+$, $r$ is strictly monotone along every causal curve there, and $r$ or $-r$, according to the time orientation, is a time function on that region.
3. In ingoing Kerr coordinates $v = t + \int (r^2 + a^2)\Delta^{-1} dr$, $\tilde\phi = \phi + \int a \Delta^{-1} dr$, the metric extends analytically across every root of $\Delta$ at which $\Sigma\ne0$, and for $a \neq 0$, $|a| \le M$, each hypersurface $\{r = r_\pm\}$ is a smooth null hypersurface. For $a = 0$ only $\{r = 2M\}$ is such a hypersurface: $r_- = 0$ lies on $\Sigma = 0$, which the chart excludes.
4. At the endpoint $|a| = M$ the region between the horizons is empty; for $|a| > M$ the ring singularity at $\Sigma = 0$ is not hidden behind any horizon.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)

## Expansion

Part 1 is the quadratic formula; $r_+ \le 2M$ and $r_- \ge 0$ follow from $0 \le M^2 - a^2 \le M^2$. For parts 2 and 3, $r$ is a coordinate in both charts and $g(dr, dr) = \Delta/\Sigma$ with $\Sigma > 0$ off the ring, so $\{r = c\}$ has a spacelike, null or timelike normal according to the sign of $\Delta(c)$. In ingoing coordinates the metric components are smooth where $\Delta = 0$, so the null case is attained. For $a = 0$ the point $r = 0$ is a curvature singularity, part 2 of the [Schwarzschild metric](../black-holes/schwarzschild-metric.md); this is context, not part of the theorem. That the null hypersurfaces are the event horizon ($r_+$) and the Cauchy horizon ($r_-$) of the maximal analytic extension is a global statement (Boyer–Lindquist, Carter), not claimed here. Whether collapse can produce $|a| > M$ is the weak cosmic censorship conjecture, an open problem, not asserted here.

## Sources

- R. H. Boyer and R. W. Lindquist, "Maximal analytic extension of the Kerr metric", Journal of Mathematical Physics 8 (1967), 265–281. https://doi.org/10.1063/1.1705193
- B. Carter, "Global structure of the Kerr family of gravitational fields", Physical Review 174 (1968), 1559–1571. https://doi.org/10.1103/PhysRev.174.1559
- M. Visser, "The Kerr spacetime: a brief introduction", arXiv:0706.0622v3, §9 (the zeros $r_\pm$ of $\Delta$ are coordinate, not curvature, singularities). https://arxiv.org/abs/0706.0622v3
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.3.2: $\Delta = (r - r_+)(r - r_-)$, the extremal bound $a \le GM$, and the continuation across $r = r_\pm$ in the Kerr coordinates (6.29).
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Cambridge Part III (2024), §7.3, Eqs. (7.4)–(7.9): Kerr coordinates, the metric (7.7) smooth at $r = r_+$, and $r = r_+$ as a null hypersurface.
