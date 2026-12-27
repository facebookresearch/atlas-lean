# Dual network LP relaxation and the single-neuron convex relaxation barrier

Every single-neuron convex relaxation of ReLU verification is upper-bounded in tightness by the joint triangle LP relaxation, whose Lagrange dual forms a backward linear network and exhibits a provable gap to exact verification.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer ReLU network ($L \ge 2$) with pre-activation box bounds $[l^{(\ell)}, u^{(\ell)}]$ over an input ball $\mathcal{B}_p(x_0, \varepsilon)$, and consider the verification problem of minimizing a linear specification $c^\top f(x)$ over $x \in \mathcal{B}_p(x_0, \varepsilon)$.

1. **Wong–Kolter dual formulation.** Relaxing every unstable ReLU neuron to its triangle convex hull $\mathcal{T}_{[l, u]}$ yields a linear program such that any feasible Lagrange dual variable $\nu$ can be evaluated in a single backward pass through a dual network, providing a guaranteed sound lower bound on $\min_{x \in \mathcal{B}_p(x_0, \varepsilon)} c^\top f(x)$.

2. **Convex relaxation barrier.** Any certification method that replaces each activation independently by a convex set containing $\mathcal{G}_{[l, u]}$ (including IBP, CROWN, DeepPoly, and dual LP relaxations) cannot exceed the tightness of the full triangle LP relaxation over the same intermediate bounds; furthermore, there exist multi-layer ReLU networks for which the triangle LP optimum is strictly looser than the exact minimum $\min_{x \in \mathcal{B}_p(x_0, \varepsilon)} c^\top f(x)$.

## Expansion

1. **Derivation of the backward dual formulation.** Starting from the triangle LP on an input box, derive the backward feasible parametrization and objective by eliminating the primal variables in the Lagrangian. Relate the full dual multipliers to the backward variables and distinguish an arbitrary feasible dual solution from one produced by a choice of slopes. For a nonpolyhedral input ball, the primal is a convex program rather than an LP; its input term in the backward bound uses the dual norm.
2. **Strict multi-layer relaxation gap witness.** Specify a two-hidden-layer ReLU network on $[-1,1]^2$, its linear objective, and its valid pre-activation bounds. Prove that a feasible triangle-LP point has strictly negative objective while the true network objective has a strictly positive minimum.

## Depends on


- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)
- [Soundness and closed-form dual-norm bounds of CROWN](crown-soundness-and-dominance-over-ibp.md)
- [Triangle relaxation of a ReLU verification objective](relu-triangle-verification-program.md)
- [Wong–Kolter backward dual recursion](wong-kolter-backward-dual-recursion.md)

## Proof depends on


- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)
- [Soundness and closed-form dual-norm bounds of CROWN](crown-soundness-and-dominance-over-ibp.md)
- [The Wong–Kolter backward value bounds the triangle optimum](wong-kolter-backward-lower-bound.md)
- [The triangle relaxation is tightest among independent convex neuron relaxations](relu-triangle-optimal-at-fixed-bounds.md)

## Sources

- E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer adversarial polytope*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 5286–5295, Theorem 1. <https://proceedings.mlr.press/v80/wong18a.html>
- H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, *A convex relaxation barrier to tight robustness verification of neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 9835–9846, Sections 3–4. <https://proceedings.neurips.cc/paper/2019/hash/246a3c5544feb054f3ea718f61adfa16-Abstract.html>
