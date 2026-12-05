# Compressed-sensing MRI recovery from undersampled k-space

If an MRI image is sparse in a unitary sparsifying transform and the undersampled k-space measurement matrix satisfies the restricted isometry property, convex $\ell_1$ minimization recovers the image exactly in the noiseless case and stably under bounded measurement noise.

**Theorem.** Let $x \in \mathbb{C}^N$ be a discretized image, let $\Psi \in \mathbb{C}^{N \times N}$ be a unitary sparsifying transform with transform coefficients $\alpha = \Psi^* x$, and let $F_\Omega \in \mathbb{C}^{m \times N}$ ($m < N$) denote the rows indexed by a k-space sampling subset $\Omega$ of the unitary discrete Fourier matrix $F$, scaled by $\sqrt{N/m}$, producing noisy k-space measurements $y = F_\Omega x + e$ with $\|e\|_2 \le \varepsilon$ ($\varepsilon \ge 0$). Put $\Phi = F_\Omega \Psi$. If $\Phi$ satisfies the [restricted isometry property](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md) of order $2s$ with constant $\delta_{2s} < \sqrt{2} - 1$, then any minimizer $\hat{\alpha}$ of

$$\min_{\tilde{\alpha} \in \mathbb{C}^N} \|\tilde{\alpha}\|_1 \qquad \text{subject to } \|\Phi \tilde{\alpha} - y\|_2 \le \varepsilon$$

yields an image estimate $\hat{x} = \Psi \hat{\alpha}$ obeying the stability bound

$$\|\hat{x} - x\|_2 \le C_0\,\frac{\|\alpha - \alpha_s\|_1}{\sqrt{s}} + C_1\,\varepsilon,$$

where $\alpha_s$ is the best $s$-term approximation of $\alpha$ and $C_0, C_1 > 0$ depend only on $\delta_{2s}$. In particular, if $\alpha$ is $s$-sparse and $\varepsilon = 0$, then $\hat{x} = x$ identically.

## Expansion

This node links the MRI k-space sensing model to the general sparse-recovery theory and needs two bridge lemmas before direct statement: (1) extending the real-vector [exact $\ell_1$ recovery](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/eq-of-sum-abs-le-of-has-rip.md) and [noisy RIP recovery](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/sqrt-sum-sq-sub-le-of-has-rip-of-noisy.md) theorems to complex-valued sensing matrices $\Phi = F_\Omega \Psi$; and (2) the Rudelson–Vershynin probabilistic RIP theorem showing that drawing $m \ge C \mu^2 s \log^4 N$ random k-space rows from a bounded orthonormal Fourier–wavelet system with coherence $\mu$ satisfies $\delta_{2s} < \sqrt{2} - 1$ with high probability.

## Depends on

- [MRI k-space signal equation](mri-k-space-signal-equation.md)
- [The restricted isometry property of order $s$ with constant $\delta$](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Proof depends on

- [Exact recovery of sparse vectors by $\ell_1$ minimization](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/eq-of-sum-abs-le-of-has-rip.md)
- [Noisy recovery](../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/sqrt-sum-sq-sub-le-of-has-rip-of-noisy.md)

## Sources

- M. Lustig, D. Donoho, and J. M. Pauly, "Sparse MRI: The application of compressed sensing for rapid MR imaging", *Magnetic Resonance in Medicine* 58(6) (2007), 1182–1195, <https://doi.org/10.1002/mrm.21391>.
- E. J. Candès, J. Romberg, and T. Tao, "Robust uncertainty principles: exact signal reconstruction from highly incomplete frequency information", *IEEE Transactions on Information Theory* 52(2) (2006), 489–509, <https://doi.org/10.1109/TIT.2005.862083>.
- E. J. Candès, "The restricted isometry property and its implications for compressed sensing", *Comptes Rendus Mathématique* 346(9–10) (2008), 589–592, <https://doi.org/10.1016/j.crma.2008.03.014>.
- M. Rudelson and R. Vershynin, "On sparse reconstruction from Fourier and Gaussian measurements", *Communications on Pure and Applied Mathematics* 61(8) (2008), 1025–1045, <https://doi.org/10.1002/cpa.20227>.
