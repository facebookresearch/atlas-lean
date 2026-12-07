# Dual network LP relaxation and the single-neuron convex relaxation barrier

Every single-neuron convex relaxation of ReLU verification is upper-bounded in tightness by the joint triangle LP relaxation, whose Lagrange dual forms a backward linear network and exhibits a provable gap to exact verification.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer ReLU network ($L \ge 2$) with pre-activation box bounds $[l^{(\ell)}, u^{(\ell)}]$ over an input ball $\mathcal{B}_p(x_0, \varepsilon)$, and consider the verification problem of minimizing a linear specification $c^\top f(x)$ over $x \in \mathcal{B}_p(x_0, \varepsilon)$.

1. **Wong–Kolter dual formulation.** Relaxing every unstable ReLU neuron to its triangle convex hull $\mathcal{T}_{[l, u]}$ yields a linear program such that any feasible Lagrange dual variable $\nu$ can be evaluated in a single backward pass through a dual network, providing a guaranteed sound lower bound on $\min_{x \in \mathcal{B}_p(x_0, \varepsilon)} c^\top f(x)$.

2. **Convex relaxation barrier.** Any certification method that replaces each activation independently by a convex set containing $\mathcal{G}_{[l, u]}$ (including IBP, CROWN, DeepPoly, and dual LP relaxations) cannot exceed the tightness of the full triangle LP relaxation over the same intermediate bounds; furthermore, there exist multi-layer ReLU networks for which the triangle LP optimum is strictly looser than the exact minimum $\min_{x \in \mathcal{B}_p(x_0, \varepsilon)} c^\top f(x)$, requiring multi-neuron convex hulls or branch-and-bound splitting for completeness.

## Expansion

A complete expansion separates the two halves of this barrier into self-contained planned leaves:

1. **Weak LP duality for the triangle relaxation (Wong–Kolter Theorem 1).** Formulate the primal triangle LP and derive the explicit backward dual-network lower bound for any dual feasible vector $\nu$.
2. **Exactness of the triangle hull among single-neuron relaxations.** Show that every convex outer relaxation of $\mathcal{G}_{[l, u]}$ contains $\mathcal{T}_{[l, u]}$, so the triangle LP lower-bounds all single-neuron relaxations.
3. **Strict multi-layer relaxation gap witness.** Construct an explicit two-hidden-layer ReLU network on $[-1, 1]^2$ where the triangle LP optimal value is strictly negative while the true network minimum is strictly positive.

## Depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)
- [Soundness, dual-norm extremization, and IBP dominance of CROWN bounds](crown-soundness-and-dominance-over-ibp.md)

## Proof depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)
- [Soundness, dual-norm extremization, and IBP dominance of CROWN bounds](crown-soundness-and-dominance-over-ibp.md)

## Sources

- E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer adversarial polytope*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 5286–5295, Theorem 1. <https://proceedings.mlr.press/v80/wong18a.html>
- H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, *A convex relaxation barrier to tight robustness verification of neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 9835–9846, Sections 3–4. <https://proceedings.neurips.cc/paper/2019/hash/246a3c5544feb054f3ea718f61adfa16-Abstract.html>
