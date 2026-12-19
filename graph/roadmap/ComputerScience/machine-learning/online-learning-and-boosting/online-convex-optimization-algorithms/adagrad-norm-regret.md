# AdaGrad-Norm: data-dependent regret $\sqrt2\, D \sqrt{\varepsilon + \sum \|g_t\|^2}$ without knowing G or T

AdaGrad-Norm is projected online gradient descent (in the [online convex optimization protocol](online-convex-optimization-and-projected-ogd.md)) with the adaptive step $\eta_t = \gamma/\sqrt{S_t}$, where $S_t = \varepsilon + \sum_{s \le t}\|g_s(x_s)\|^2$ accumulates the observed squared subgradient norms ($\varepsilon \ge 0$, $\gamma > 0$). If $S_t=0$, take $\eta_t=0$ and leave $x_{t+1}=x_t$. Let $K$ have diameter at most $D > 0$ and $x_0 \in K$. With $\gamma = D/\sqrt2$, for every $u \in K$ and $T$,

$$
\sum_{t<T}(f_t(x_t) - f_t(u)) \le \sqrt2\, D\sqrt{\varepsilon + \sum_{t<T}\|g_t(x_t)\|^2} - \frac{D}{\sqrt2}\sqrt{\varepsilon}.
$$

In particular, if $\|g_t\| \le G$ on $K$ and $\varepsilon = 0$, the regret is at most $\sqrt2\, GD\sqrt{T}$, without prior knowledge of $G$ or $T$.

## Proof sketch

For $T=0$ the bound is immediate. For $T\ge 1$, apply the one-round descent inequality to the unprojected step and then use the projection's distance bound to the comparator $u$. Sum with the nondecreasing weights $w_t=\sqrt{S_t}/(2\gamma)$. On rounds with $S_t=0$, the subgradient is zero and the regret contribution is nonpositive. The weighted telescoping bound and the diameter bound give

$$
\frac{D^2}{2\gamma}\sqrt{S_{T-1}}+\frac{\gamma}{2}\sum_{t<T}\frac{\|g_t(x_t)\|^2}{\sqrt{S_t}},
$$

where the summand is zero when $S_t=0$. The square-root telescoping lemma bounds the sum by $2(\sqrt{S_{T-1}}-\sqrt\varepsilon)$, and $\gamma=D/\sqrt2$ minimizes $D^2/(2\gamma)+\gamma$.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](online-convex-optimization-and-projected-ogd.md)

## Proof depends on

- [Telescoping lemma $\sum a_t/\sqrt{\varepsilon + \sum_{s \le t} a_s} \le 2(\sqrt{\varepsilon + \sum a_t} - \sqrt{\varepsilon})$](adaptive-square-root-telescoping-lemma.md)
- [One-round descent inequality for projected gradient steps](../anytime-online-gradient-descent/ogd-descent-step.md)
- [Telescoping bound with nondecreasing weights](../anytime-online-gradient-descent/ogd-telescope-le.md)

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019, arXiv:1912.13213v10, §4.2.1, Eqs. (4.3)–(4.4) and Theorem 4.14 (zero offset).
- `Cslib.MachineLearning.AdaGrad.adagradNorm_regret_le` and `Cslib.MachineLearning.AdaGrad.adagradNormIter` in `CSLibExt/MachineLearning/AdaGrad.lean` at `753c9eb2b4d7`, for the offset $\varepsilon$ and the zero-step convention.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
