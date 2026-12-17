# Saddle-to-saddle SGD dynamics for monomial and compositional leap targets

For isotropic Gaussian single-monomial and compositional-sum targets with leaps $D_l \ge 2$, two-phase layerwise SGD moves support weights to $\pm \Delta$ while keeping off-support weights near spherical initialization, achieving $\tilde{O}(d^{D_l - 1})$ phase times under adaptive step sizes when the leaps increase.

Let $P \ge 1$ be fixed, let $x_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_d)$, and consider two-layer neural-network training with two-phase layerwise SGD on isotropic Gaussian targets $f^*(x) = h^*(x_1, \dots, x_P)$ under Assumption 7 of Abbe, Boix-Adserà, and Misiakiewicz (2023):

1. **Single monomial and sum of monomials (Theorem 8).** For a monomial target $h^*(z) = \operatorname{He}_{k_1}(z_1) \cdots \operatorname{He}_{k_P}(z_P)$ of degree (and leap) $D = k_1 + \cdots + k_P \ge 2$, running the first-layer phase of Algorithm 1 (layerwise online SGD with projected spherical first-layer steps), under its conditions on $r$, $\Delta$, $\rho$, $\kappa$, and $d$, for $T_1 = C_0 d^{D - 1} (\log d)^{C_0}$ steps with step size $\eta_1 = (C_1 \kappa d^{D/2} (\log d)^{C_1})^{-1}$ moves, with probability at least $1 - M d^{-C^*}$ (for any $C^* > 0$, with constants $C_i$ depending only on $D$, $K$, and $C^*$), the support weights of each neuron $j$ with $a_j^0 \mu_D(\sigma) (w_{j, 1}^0)^{k_1} \cdots (w_{j, P}^0)^{k_P} > 0$ to $|w_{j, i}^{T_1} - \operatorname{sign}(w_{j, i}^0)\Delta| \le C_5 / \sqrt{d \log d}$ ($i \le P$) while off-support weights remain near initialization ($|w_{j, i}^{T_1} - w_{j, i}^0| \le C_6 r^2 / \sqrt{d}$ for $i > P$ with $\sum_{i > P} (w_{j, i}^{T_1})^2 = 1$), whereas stopping before $T_1 / (C_4 (\log d)^{C_4})$ leaves weights near initialization.
2. **Sequential alignment and second-layer fitting (Theorem 10 and Corollaries 9 and 11).** For compositional sums of Equation (11) with constant step size (Theorem 10), each block of leap $D_l$ aligns in $d^{(D_l + D)/2 - 1} \operatorname{polylog}(d)$ steps; in the case of increasing leaps, with adaptive phase step sizes $\eta_l$ (Appendix D.2.1), each leap phase takes $T_l = C_0 d^{D_l - 1} (\log d)^{C_0}$ steps. Second-layer ridge fitting yields vanishing test risk for single monomials $z_1 \cdots z_D$ or $\operatorname{He}_D(z_1)$ (Corollary 9) and, for a suitable activation $\sigma$ satisfying Assumption 7, for the multilinear compositional targets of Equation (12) (Corollary 11, stated informally in the main text).

## Remarks

Abbe, Boix-Adserà, and Misiakiewicz (COLT 2023) conjecture that, for targets $f^*(x) = h^*(Mx)$ with $P = O_d(1)$ latent coordinates on Gaussian or uniform Boolean inputs, and for all $h^*$ outside a Lebesgue-null set of coefficients for each fixed set of nonzero basis elements, a fully connected network with $\operatorname{poly}(d)$ edges and rotationally invariant initialization, trained by $t$ steps of online SGD on the square loss, reaches risk at most $\varepsilon$ if and only if $t = \tilde{\Omega}(d^{\max(\operatorname{Leap}(h^*) - 1, 1)}) \operatorname{poly}(1/\varepsilon)$.

## Depends on


- [Leap complexity of a multi-index target function](leap-complexity-of-multi-index-function.md)
- [Merged-staircase property characterizes linear-sample SGD learnability](merged-staircase-characterizes-linear-time-sgd.md)
- [Online SGD sample complexity for single-index recovery](online-sgd-weak-recovery-sample-complexity.md)
- [First-layer projection with a shrinking spherical mask](shrinking-mask-first-layer-projection.md)
- [Nested sums of Hermite monomials](nested-hermite-monomial-sum.md)

## Proof depends on


- [Merged-staircase property characterizes linear-sample SGD learnability](merged-staircase-characterizes-linear-time-sgd.md)
- [Online SGD sample complexity for single-index recovery](online-sgd-weak-recovery-sample-complexity.md)
- [Tail bound for a noisy Gaussian Hermite monomial](gaussian-hermite-monomial-label-tail.md)
- [Comparison bounds for discrete power growth](discrete-power-growth-comparison.md)

## Expansion

1. **Single-monomial saddle escape (Theorem 8 and Appendix C).** The projection, label-tail estimate, and scalar comparison are ingredients of the first-layer analysis. The remaining argument separates support drift from stochastic fluctuations, controls the accumulated projection and martingale errors, and proves support escape by $T_1=C_0d^{D-1}(\log d)^{C_0}$ and persistence near initialization through $T_1/(C_4(\log d)^{C_4})$. It also proves that the off-support coordinates stay near initialization and together have unit Euclidean norm at the end of the first layer.

2. **Sequential support alignment (Theorem 10 and Appendices D.1 and D.2.1).** The nested target definition identifies the blocks, and the scalar comparison bounds growth once the appropriate drift inequalities hold. The remaining induction must establish those inequalities, keep previously aligned blocks stable and later blocks small, and derive the constant-step phase time $\widetilde O(d^{(D_\ell+D)/2-1})$, with $D$ the largest leap. For increasing leaps, the adaptive-step argument of Theorem 19 must control drift and martingale errors under the phase-dependent schedule and establish the phase lengths $T_\ell=C_0d^{D_\ell-1}(\log d)^{C_0}$.

3. **Second-layer fitting (Corollaries 9 and 11 and Appendices E.1 and E.2).** The ridge-fitting arguments must establish the low-risk guarantees after the first layer is frozen, for $z_1\cdots z_D$ and $\operatorname{He}_D(z_1)$ in Corollary 9 and the multilinear nested sums of Equation (12) in Corollary 11. The latter uses a suitable activation satisfying Assumption 7, not every activation satisfying it. The small-width early-stopping obstruction in Corollary 9(b) is a separate part of the fitting analysis.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics*, Proceedings of the 36th Conference on Learning Theory (COLT 2023), PMLR 195, 2552–2623, the conjecture, Assumption 7, Theorem 8, Corollary 9, Theorem 10, Corollary 11, and Appendix D.2.1. <https://proceedings.mlr.press/v195/abbe23a.html>
