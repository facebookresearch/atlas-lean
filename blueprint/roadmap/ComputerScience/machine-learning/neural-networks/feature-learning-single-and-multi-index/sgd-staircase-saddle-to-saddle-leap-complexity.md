# Saddle-to-saddle SGD dynamics for monomial and compositional leap targets

For isotropic Gaussian single-monomial and compositional-sum targets with leaps $D_l \ge 2$, two-phase layerwise SGD sequentially moves support weights to $\pm \Delta$ while keeping off-support weights near their spherical initialization, achieving $\tilde{O}(d^{D_l - 1})$ phase times under adaptive step sizes.

Let $P \ge 1$ be fixed, let $x_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_d)$, and consider two-layer neural-network training with two-phase layerwise SGD on isotropic Gaussian targets $f^*(x) = h^*(x_1, \dots, x_P)$ under Assumption 1 of Abbe, Boix-Adserà, and Misiakiewicz (2023):

1. **Single monomial and sum of monomials (Theorem 1).** For a monomial target of leap/degree $D \ge 2$, running first-layer training for $T_1 = C_0 d^{D - 1} (\log d)^{C_0}$ steps with step size $\eta_1 = (C_1 \kappa d^{D/2} (\log d)^{C_1})^{-1}$ moves each favorably initialized neuron's support weights to $|w_{j, i}^{T_1} - \operatorname{sign}(w_{j, i}^0)\Delta| \le C_5 / \sqrt{d \log d}$ ($i \le P$) while off-support weights remain near initialization ($|w_{j, i}^{T_1} - w_{j, i}^0| \le C_6 r^2 / \sqrt{d}$ for $i > P$ with $\sum_{i > P} (w_{j, i}^{T_1})^2 = 1$), whereas stopping before $T_1 / (C_4 (\log d)^{C_4})$ leaves weights near initialization.
2. **Sequential saddle-to-saddle dynamics and second-layer fitting (Theorems 2–3 and Corollaries 1–2).** For compositional sums of Equation (11) with constant step size (Theorem 2), each block of leap $D_l$ aligns in $d^{(D_l + D)/2 - 1} \operatorname{polylog}(d)$ steps; with adaptive phase step sizes $\eta_l$ on Equation (60) (Theorem 3), each leap phase takes $T_l = C_0 d^{D_l - 1} (\log d)^{C_0}$ steps. Second-layer ridge fitting yields vanishing test risk for single monomials $z_1 \cdots z_D$ or $\operatorname{He}_D(z_1)$ (Corollary 1) and for the multilinear compositional targets of Equation (12) (Corollary 2).

Extending the $\tilde{\Theta}(d^{\max(\operatorname{Leap}(h^*) - 1, 1)})$ threshold to general low-latent-dimension Gaussian or Boolean functions trained by online SGD is posed as Conjecture 1 in Abbe, Boix-Adserà, and Misiakiewicz (2023).

## Depends on

- [Leap complexity of a multi-index target function](leap-complexity-of-multi-index-function.md)
- [Merged-staircase property characterizes linear-sample SGD learnability](merged-staircase-characterizes-linear-time-sgd.md)
- [Online SGD sample complexity for single-index recovery](online-sgd-weak-recovery-sample-complexity.md)

## Proof depends on

- [Merged-staircase property characterizes linear-sample SGD learnability](merged-staircase-characterizes-linear-time-sgd.md)
- [Online SGD sample complexity for single-index recovery](online-sgd-weak-recovery-sample-complexity.md)

## Expansion

A complete expansion develops Theorems 1–3 and Corollaries 1–2 of Abbe, Boix-Adserà, and Misiakiewicz (2023):

1. **Single-monomial saddle escape (Theorem 1).** Decompose the first-layer gradient dynamics into drift on support coordinates $i \le P$ versus noise on off-support coordinates $i > P$ (which retain unit $\ell_2$ norm), proving escape in $T_1 = C_0 d^{D - 1} (\log d)^{C_0}$ steps and early-stopping failure below $T_1 / (C_4 (\log d)^{C_4})$.
2. **Sequential support alignment across leaps (Theorems 2 and 3).** Induct over the nested leap blocks of Equation (11) (constant step size, phase time $\tilde{O}(d^{(D_l + D)/2 - 1})$) and Equation (60) (adaptive step size, phase time $T_l = C_0 d^{D_l - 1} (\log d)^{C_0}$).
3. **Second-layer fitting (Corollaries 1 and 2).** Fit second-layer weights by ridge regression for $z_1 \cdots z_D$ / $\operatorname{He}_D(z_1)$ (Corollary 1) and the multilinear compositional class of Equation (12) (Corollary 2).

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics*, Proceedings of the 36th Conference on Learning Theory (COLT 2023), PMLR 195, 2552–2623, Conjecture 1, Theorem 1, Theorem 2, Theorem 3, and Corollaries 1–2. <https://proceedings.mlr.press/v195/abbe23a.html>
