# Merged-staircase property characterizes linear-sample SGD learnability

For sparse Boolean functions of $P = O(1)$ coordinates on $\{\pm 1\}^d$ trained by mean-field online SGD on two-layer neural networks, the merged-staircase property is necessary—and, for generic Fourier coefficients with bounded degree-$2^{8P}$ activation $(1 + x)^L$, sufficient—for achieving vanishing risk in $n = O(d)$ samples.

Let $P \ge 1$ be fixed, let $x_1, \dots, x_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\{\pm 1\}^d)$, and let $f^*(x) = h^*(x_{i_1}, \dots, x_{i_P})$ be a sparse Boolean multi-index target with $h^* : \{\pm 1\}^P \to \mathbb{R}$. Consider a two-layer neural network trained by one-pass (online) SGD in the mean-field scaling ($n = \lfloor T d \rfloor$ samples) with mean-field measure $\rho_t$ from coordinate-symmetric initialization:

1. **Necessity of MSP (Theorems 6 and 7).** If $h^*$ does not satisfy the merged-staircase property, then there exists a constant $c > 0$ such that for any step-size schedules $\xi^a, \xi^w : \mathbb{R} \to \mathbb{R}$ and regularizations $\lambda_a, \lambda_w \ge 0$, the limiting mean-field risk stays bounded away from zero for all finite times:

$$
\inf_{t \ge 0} R(\rho_t) \ge c > 0.
$$

2. **Generic sufficiency of MSP (Theorem 9).** Conversely, for any MSP set structure $\mathcal{S} \subseteq 2^{[P]}$, almost every $h^*$ with support $\mathcal{S}$ (under Lebesgue measure $\mu_{\mathcal{S}}$ on the nonzero Fourier coefficients) is strongly $O(d)$-SGD-learnable using an activation function $\sigma$ equal to $(1 + x)^L$ on $(-1, 1)$ (with $L = 2^{8P}$) and bounded elsewhere (or generic degree-$L$ polynomial activations).

## Depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)
- [Mean-field representation of two-layer neural networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-two-layer-network-representation.md)
- [Mean Field Risk](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-risk.md)

## Proof depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)
- [Mean-field representation of two-layer neural networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-two-layer-network-representation.md)
- [Mean Field Network empirical Law](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-network-empirical-law.md)

## Expansion

A complete expansion structures the proof of Theorems 6, 7, and 9 in Abbe, Boix-Adserà, and Misiakiewicz (2022):

1. **Mean-field PDE reduction to $P$-dimensional dynamics (Theorem 6).** Show that for $n = \lfloor T d \rfloor$, online SGD concentrates around a low-dimensional mean-field PDE on the $P$ active coordinates plus one aggregate radial coordinate of the $d - P$ irrelevant weights.
2. **Symmetry invariance for non-MSP targets (Theorem 7).** Prove that permutation and sign-flip symmetries among coordinates outside the MSP closure leave the zero-weight subspace invariant, forcing $\inf_{t \ge 0} R(\rho_t) \ge c > 0$.
3. **Analyticity and sequential coordinate activation under MSP (Theorem 9).** Expand the mean-field flow in powers of $t$ for $\sigma(x) = (1 + x)^L$ ($L = 2^{8P}$) along an MSP ordering to show non-vanishing polynomial coupling into every active coordinate, followed by global convergence on the $P$-dimensional subspace.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Theorem 6, Theorem 7, and Theorem 9. <https://proceedings.mlr.press/v178/abbe22a.html>
