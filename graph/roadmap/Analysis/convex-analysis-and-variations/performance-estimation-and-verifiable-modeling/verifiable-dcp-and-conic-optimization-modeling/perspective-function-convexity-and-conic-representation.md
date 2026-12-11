# Perspective operation convexity and conic epigraph closure

If $f \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ is proper, closed, and convex, its perspective $P_f(x, t) = t f(x/t)$ on $\{(x, t) : t > 0,\, x/t \in \operatorname{dom} f\}$ is jointly convex in $(x, t)$ and its closed epigraph is the closure of the positive conical hull of $\operatorname{epi}(f) \times \{1\}$, yielding conic representations of quadratic-over-linear and relative-entropy atoms.

Let $f \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ be proper, lower semicontinuous (closed), and convex. The **perspective** of $f$ is the function $P_f \colon \mathbb{R}^n \times \mathbb{R}_{>0} \to \mathbb{R} \cup \{+\infty\}$ defined by

$$
P_f(x, t) := t\, f\!\left(\frac{x}{t}\right) \qquad (t > 0),
$$

extended to $t = 0$ via the recession function $\overline{P}_f(x, 0) = f_\infty(x) := \lim_{\alpha \to +\infty} \frac{f(x_0 + \alpha x) - f(x_0)}{\alpha}$ (independent of $x_0 \in \operatorname{dom} f$) and $+\infty$ for $t < 0$.

**Joint convexity:** $P_f$ is jointly convex in $(x, t)$ on $\mathbb{R}^n \times \mathbb{R}_{>0}$, because for $t_1, t_2 > 0$, $\theta \in [0, 1]$, and $t_\theta := \theta t_1 + (1 - \theta) t_2 > 0$,

$$
P_f\bigl(\theta x_1 + (1 - \theta) x_2,\, t_\theta\bigr) = t_\theta\, f\!\left(\frac{\theta t_1}{t_\theta}\frac{x_1}{t_1} + \frac{(1 - \theta) t_2}{t_\theta}\frac{x_2}{t_2}\right) \le \theta t_1 f\!\left(\frac{x_1}{t_1}\right) + (1 - \theta) t_2 f\!\left(\frac{x_2}{t_2}\right).
$$

**Conic epigraph:** $(x, t, s) \in \operatorname{epi}(P_f)$ with $t > 0$ holds if and only if $(x/t, s/t) \in \operatorname{epi}(f)$, and because $f$ is proper, closed, and convex, $\operatorname{epi}(\overline{P}_f)$ is a closed convex cone.

**Canonical DCP atoms:** Applying perspective to $f(x) = \|x\|_2^2$ yields the quadratic-over-linear atom $\|x\|_2^2 / t \le s$ (a rotated second-order cone constraint); applying perspective to $f(x) = -\log x$ or $x \log x$ yields the relative-entropy (exponential-cone) atom.

## Depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)

## Proof depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.2.6, [book site](https://web.stanford.edu/~boyd/cvxbook/).
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 5 and Theorem 8.5, [doi:10.1515/9781400873173](https://doi.org/10.1515/9781400873173).
