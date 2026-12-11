# Zhang's theorem on successive minima

For a relatively semipositive Hermitian line bundle $\overline{L}$ with ample generic fiber on a projective arithmetic variety $X$ of relative dimension $d$, the normalized height of $X$ is bounded above by the essential minimum and below by the average of the essential minimum and $d$ copies of the absolute minimum.

**Theorem (Zhang, 1995, Theorem 5.2 — Fundamental inequality for successive minima).** Let $X$ be an integral projective flat scheme over $\mathbb{Z}$ of relative dimension $d \ge 0$ (absolute dimension $d + 1$), and let $\overline{L}$ be a relatively semipositive Hermitian line bundle on $X$ whose generic fiber $L_{\mathbb{Q}}$ is ample (so $\deg_{L}(X_{\mathbb{Q}}) = c_1(L_{\mathbb{Q}})^d \cdot [X_{\mathbb{Q}}] > 0$). Let

$$
h_{\overline{L}}(X) := \widehat{\deg}\bigl(\hat{c}_1(\overline{L})^{d+1} \mid X\bigr)
$$

be the Arakelov height of $X$. Then the successive minima $\mu_1 \ge \mu_2 \ge \dots \ge \mu_{d+1}$ (where $\mu_1 = \mu^{\mathrm{ess}}_{\overline{L}}(X)$ and $\mu_{d+1} = \mu^{\inf}_{\overline{L}}(X)$) satisfy

$$
\mu^{\mathrm{ess}}_{\overline{L}}(X) \;\ge\; \frac{h_{\overline{L}}(X)}{(d + 1)\,\deg_L(X_{\mathbb{Q}})} \;\ge\; \frac{1}{d + 1}\sum_{j=1}^{d+1} \mu_j \;\ge\; \frac{1}{d + 1}\Bigl(\mu^{\mathrm{ess}}_{\overline{L}}(X) + d\,\mu^{\inf}_{\overline{L}}(X)\Bigr).
$$

In particular, if $\mu^{\inf}_{\overline{L}}(X) \ge 0$ (for example, for a symmetric ample line bundle on an abelian variety with its canonical Néron–Tate metric, where $\hat{h} \ge 0$), then $\mu^{\mathrm{ess}}_{\overline{L}}(X) = 0$ if and only if $h_{\overline{L}}(X) = 0$.

## Expansion

This is an umbrella theorem underpinning arithmetic equidistribution and the Bogomolov conjecture. Required sub-nodes include:

- Zhang's arithmetic ampleness criterion (already in the graph) and construction of bases of small global sections via Minkowski's second theorem;
- Zhang's arithmetic Hilbert–Samuel theorem for relatively semipositive Hermitian line bundles (already in the graph);
- inductive slicing by hypersurfaces of small sup-norm to establish the lower bound in terms of $\mu_1, \dots, \mu_{d+1}$ and the upper bound $\frac{h_{\overline{L}}(X)}{(d+1)\deg_L(X_{\mathbb{Q}})} \le \mu^{\mathrm{ess}}_{\overline{L}}(X)$.

## Depends on

- [Essential minimum and absolute minimum of a subvariety](essential-minimum-of-a-subvariety.md)
- [Arithmetic Hilbert–Samuel theorem](../../../arakelov-geometry/arithmetic-hilbert-samuel-theorem.md)
- [Zhang's arithmetic ampleness theorem](../../../arakelov-geometry/arithmetic-ampleness-theorem.md)
- [Height of a cycle](../../../arakelov-geometry/height-of-a-cycle.md)

## Proof depends on

- [Essential minimum and absolute minimum of a subvariety](essential-minimum-of-a-subvariety.md)
- [Arithmetic Hilbert–Samuel theorem](../../../arakelov-geometry/arithmetic-hilbert-samuel-theorem.md)
- [Zhang's arithmetic ampleness theorem](../../../arakelov-geometry/arithmetic-ampleness-theorem.md)
- [Extension of small sections and bases of small sections](../../../arakelov-geometry/extension-of-small-sections.md)

## Sources

- Shou-Wu Zhang, *Positive line bundles on arithmetic varieties*, Journal of the American Mathematical Society 8 (1995), no. 1, 187–221, Theorem 5.2, <https://doi.org/10.1090/S0894-0347-1995-1254133-7>.
- Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4, Cambridge University Press, 2006, Chapter 4, <https://doi.org/10.1017/CBO9780511542879>.
