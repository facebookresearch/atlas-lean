# Probit-Lipschitz property of Gaussian-smoothed functions

For any measurable function $f : \mathbb{R}^d \to [0, 1]$ smoothed with $\mathcal{N}(0, \sigma^2 I_d)$ ($\sigma > 0$), the probit transform $x \mapsto \Phi^{-1}(P_\sigma f(x))$ is $(1 / \sigma)$-Lipschitz in Euclidean norm wherever $P_\sigma f(x) \in (0, 1)$.

Let $d \ge 1$ and $\sigma > 0$, let $f : \mathbb{R}^d \to [0, 1]$ be Borel measurable, and define the Gaussian-smoothed expectation

$$
P_\sigma f(x) = \mathbb{E}_{Z \sim \mathcal{N}(0, I_d)}\bigl[f(x + \sigma Z)\bigr], \qquad x \in \mathbb{R}^d.
$$

Suppose $f$ is not almost everywhere $0$ and not almost everywhere $1$, so that $P_\sigma f(x) \in (0, 1)$ for every $x \in \mathbb{R}^d$.

Then the function $x \mapsto \Phi^{-1}(P_\sigma f(x))$ is smooth and globally $(1 / \sigma)$-Lipschitz with respect to the Euclidean norm:

$$
\bigl|\Phi^{-1}(P_\sigma f(x + \delta)) - \Phi^{-1}(P_\sigma f(x))\bigr| \le \frac{\|\delta\|_2}{\sigma} \qquad \text{for all } x, \delta \in \mathbb{R}^d,
$$

equivalently $\|\nabla_x \Phi^{-1}(P_\sigma f(x))\|_2 \le \frac{1}{\sigma}$ everywhere. Combining this with the margin condition $\Phi^{-1}(p_a(x)) > 0$ immediately recovers the certified $\ell_2$ radius $\sigma \Phi^{-1}(p_a(x))$ (and $\frac{\sigma}{2}(\Phi^{-1}(p_a(x)) - \Phi^{-1}(p_b(x)))$ across classes).

**Proof.** Applying the shifted-Gaussian Neyman–Pearson lower bound to $h = f$ gives $P_\sigma f(x + \delta) \ge \Phi(\Phi^{-1}(P_\sigma f(x)) - \|\delta\|_2 / \sigma)$; since $\Phi^{-1}$ is strictly increasing on $(0, 1)$, $\Phi^{-1}(P_\sigma f(x + \delta)) \ge \Phi^{-1}(P_\sigma f(x)) - \|\delta\|_2 / \sigma$. Swapping $x$ and $x + \delta$ yields the reverse inequality.

## Depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)
- [Lower bound on a smoothed class probability at a perturbed input](../randomized-smoothing-the-certified-radius/smoothed-prob-lower.md)

## Proof depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)
- [Lower bound on a smoothed class probability at a perturbed input](../randomized-smoothing-the-certified-radius/smoothed-prob-lower.md)

## Sources

- H. Salman, J. Li, I. Razenshteyn, P. Zhang, H. Zhang, S. Bubeck, and G. Yang, *Provably robust deep learning via adversarially trained smoothed classifiers*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11292–11303, Lemma 2. <https://proceedings.neurips.cc/paper/2019/hash/3a24b25a7b092a252166a1641ae953e7-Abstract.html>
