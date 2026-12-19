# Soft-thresholding as the proximal operator of the $\ell^1$ norm

On $\ell^2(\mathbb{N})$ (and $\mathbb{R}^n$), the proximal operator of a positively weighted $\ell^1$ penalty $\sum_i w_i |x_i|$ is the coordinatewise soft-thresholding operator $S_{w}(z)_i = \operatorname{sign}(z_i) \max(|z_i| - w_i, 0)$, which is firmly nonexpansive.

**Lemma.** Let $w = (w_i)_{i \in I}$ be a family of positive real weights indexed by $I = \mathbb{N}$ or $I = \{1, \dots, n\}$ with $\inf_{i \in I} w_i > 0$, and define $\Phi_w(x) := \sum_{i \in I} w_i |x_i| \in [0, \infty]$ on the real Hilbert space $\ell^2(I)$. For every $z \in \ell^2(I)$ and $\tau > 0$, the unique minimizer of $x \mapsto \frac{1}{2}\|x - z\|_{\ell^2}^2 + \tau \Phi_w(x)$ is the **soft-thresholding operator** $S_{\tau w}(z) \in \ell^2(I)$ given coordinatewise by

$$
\bigl(S_{\tau w}(z)\bigr)_i := \begin{cases} z_i - \tau w_i & \text{if } z_i > \tau w_i, \\ 0 & \text{if } |z_i| \le \tau w_i, \\ z_i + \tau w_i & \text{if } z_i < -\tau w_i. \end{cases}
$$

Moreover, $S_{\tau w} : \ell^2(I) \to \ell^2(I)$ is **firmly nonexpansive**,

$$
\bigl\|S_{\tau w}(z) - S_{\tau w}(z')\bigr\|_{\ell^2}^2 \le \bigl\langle z - z',\, S_{\tau w}(z) - S_{\tau w}(z') \bigr\rangle_{\ell^2} \qquad \bigl(z, z' \in \ell^2(I)\bigr)
$$

(hence nonexpansive), and maps every $z \in \ell^2(I)$ to a finitely supported sequence.

**Proof.** The objective separates coordinatewise into $\sum_{i \in I} \bigl(\frac{1}{2}(x_i - z_i)^2 + \tau w_i |x_i|\bigr)$. By Fermat's rule for convex functions, $x_i$ minimizes the $i$-th summand iff $z_i - x_i \in \tau w_i \partial |\cdot|(x_i)$, which holds uniquely at $x_i = (S_{\tau w}(z))_i$. Because $|(S_{\tau w}(z))_i| \le |z_i|$ and $|z_i| > \tau \inf_j w_j$ holds for only finitely many $i$ when $z \in \ell^2(I)$, $S_{\tau w}(z)$ has finite support. Monotonicity of $\partial \Phi_w$ implies $\langle (z - S_{\tau w}(z)) - (z' - S_{\tau w}(z')), S_{\tau w}(z) - S_{\tau w}(z') \rangle \ge 0$, which rearranges to firm nonexpansiveness.

## Depends on

- [The proximal map of a lower semicontinuous convex function](../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Subdifferential of a convex function](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [The proximal map of a lower semicontinuous convex function](../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Fermat's rule for convex functions](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md)

## Sources

- I. Daubechies, M. Defrise, and C. De Mol, [*An iterative thresholding algorithm for linear inverse problems with a sparsity constraint*](https://doi.org/10.1002/cpa.20042), Comm. Pure Appl. Math. 57(11) (2004), 1413–1457: Section 2.
- P. L. Combettes and V. R. Wajs, [*Signal recovery by proximal forward-backward splitting*](https://doi.org/10.1137/050626090), Multiscale Model. Simul. 4(4) (2005), 1168–1200: Section 3.
