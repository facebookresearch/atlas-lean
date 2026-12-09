# Elementary properties of generalized Bregman distances

Generalized Bregman distances are nonnegative, convex in their first argument, vanish on the diagonal, and reduce to half the squared Hilbert norm for $\mathcal{R}(x) = \frac{1}{2}\|x\|_H^2$.

**Lemma.** Let $X$ be a real Banach space and let $\mathcal{R} : X \to (-\infty, \infty]$ be a proper convex functional.

1. **Nonnegativity and diagonal vanishing:** For every $v \in \mathcal{D}(\mathcal{R})$, $\xi \in \partial \mathcal{R}(v)$, and $u \in X$, $D_{\mathcal{R}}^{\xi}(u, v) \ge 0$ and $D_{\mathcal{R}}^{\xi}(v, v) = 0$. If $\mathcal{R}$ is strictly convex on $\mathcal{D}(\mathcal{R})$, then $D_{\mathcal{R}}^{\xi}(u, v) = 0$ if and only if $u = v$.
2. **Convexity in the first argument:** For fixed $v$ and $\xi \in \partial \mathcal{R}(v)$, the map $u \mapsto D_{\mathcal{R}}^{\xi}(u, v)$ is convex on $X$, and its subdifferential at $u \in \mathcal{D}(\mathcal{R})$ is $\partial \mathcal{R}(u) - \xi$.
3. **Quadratic Hilbert case:** When $X = H$ is a real Hilbert space and $\mathcal{R}(x) = \frac{1}{2}\|x\|_H^2$, $\partial \mathcal{R}(v) = \{v\}$ and $D_{\mathcal{R}}^v(u, v) = \frac{1}{2}\|u - v\|_H^2$.

**Proof.** Nonnegativity is the definition of $\xi \in \partial \mathcal{R}(v)$. Convexity in $u$ holds because $u \mapsto -\mathcal{R}(v) - \langle \xi, u - v \rangle$ is continuous and affine. Part (3) follows from $\frac{1}{2}\|u\|^2 - \frac{1}{2}\|v\|^2 - \langle v, u - v \rangle = \frac{1}{2}\|u - v\|^2$.

For distinct base points in the effective domain, see the [three-point identity for Bregman divergences](../../convex-analysis-and-variations/mirror-descent/bregman-three-point.md), using the chosen subgradient at each base point. At a repeated base point $v$, two choices $\xi,\eta\in\partial\mathcal R(v)$ may differ: for $u,v\in\mathcal D(\mathcal R)$, $D_{\mathcal R}^{\xi}(u,v)-D_{\mathcal R}^{\eta}(u,v)=\langle\eta-\xi,u-v\rangle$.

## Depends on

- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)

## Proof depends on

- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)
- [Subdifferential of a convex function](../../convex-analysis-and-variations/subdifferential-calculus/convex-subdifferential.md)

## Sources

- M. Burger and S. Osher, [*Convergence rates of convex variational regularization*](https://doi.org/10.1088/0266-5611/20/5/005), Inverse Problems 20(5) (2004), 1411–1421: Section 2.
- O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, [*Variational Methods in Imaging*](https://doi.org/10.1007/978-0-387-69277-7), Springer, 2009: Section 3.2.
