# Aguilar-Balslev-Combes Complex-Scaling Theorem

For dilation-analytic many-body Hamiltonians, including atoms and molecules with all nuclei dynamical, complex dilation rotates the continuous spectrum about the thresholds, leaves bound states fixed, and uncovers resonances as angle-independent complex eigenvalues.

Let $H=T+V$ be an $N$-body Schroedinger operator on $L^2(X)$, where $X\cong\mathbb{R}^{3(N-1)}$ is the configuration space with the center of mass removed, $T\ge0$ is the kinetic energy, and $V=\sum_{i<j}V_{ij}(x_i-x_j)$ with real pair potentials. For real $\theta$ let $(U(\theta)\psi)(x)=e^{3(N-1)\theta/2}\psi(e^{\theta}x)$, so that $H(\theta)=U(\theta)HU(\theta)^{-1}=e^{-2\theta}T+V(\theta)$ with $V(\theta)(x)=V(e^{\theta}x)$. Assume dilation analyticity: for some $0<\alpha\le\pi/2$, each map $\theta\mapsto V_{ij}(e^{\theta}\,\cdot)(-\Delta+1)^{-1}$ extends from $\mathbb{R}$ to an analytic compact-operator-valued function on $S_\alpha=\{|\operatorname{Im}\theta|<\alpha\}$. Coulomb pair potentials $Z_iZ_j/|x|$, for which $V_{ij}(e^{\theta}x)=e^{-\theta}V_{ij}(x)$, satisfy this with $\alpha=\pi/2$. Then $H(\theta)$ extends to an analytic family of type A on $S_\alpha$, and for $0<\operatorname{Im}\theta<\alpha$:

1. (Essential spectrum.) Let $\mathcal{T}(\theta)$ be the set of thresholds: sums of discrete eigenvalues of the dilated internal Hamiltonians of the clusters, over all decompositions of the $N$ particles into at least two clusters, a single particle contributing $0$. Then

    $$
    \sigma_{\mathrm{ess}}(H(\theta))=\bigcup_{\tau\in\mathcal{T}(\theta)}\left\{\tau+e^{-2i\operatorname{Im}\theta}s:s\ge0\right\}.
    $$

2. (Discrete spectrum.) The discrete eigenvalues of $H(\theta)$ depend only on $\operatorname{Im}\theta$, and an eigenvalue present for $\operatorname{Im}\theta=\vartheta_0$ remains an eigenvalue, with the same algebraic multiplicity, for all $\vartheta_0\le\operatorname{Im}\theta<\alpha$.

3. (Bound states.) The real eigenvalues of $H(\theta)$ that are not thresholds are exactly the non-threshold eigenvalues of $H$; the non-threshold eigenvalues of $H$ have finite multiplicity and can accumulate only at thresholds, and $H$ has no singular continuous spectrum.

4. (Resonances.) The non-real eigenvalues of $H(\theta)$ lie in the lower half plane, in the sectors swept out by the rotated half-lines, and are exactly the poles of the meromorphic continuation of $z\mapsto\langle f,(H-z)^{-1}g\rangle$ from the upper half plane across $\sigma_{\mathrm{ess}}(H)$, for $f,g$ in a dense set of dilation-analytic vectors.

## Context

Complex scaling turns resonance positions and widths into eigenvalues of a non-self-adjoint operator, the foundation of complex-rotation calculations of autoionizing, predissociating and shape-resonance states in atoms and molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Analyticity of $H(\theta)$ in $\theta$ follows from relative compactness of the dilated pair potentials with respect to $T$. The essential spectrum is computed by a dilated HVZ argument: Weinberg-van Winter equations or geometric partitions of unity reduce it to the spectra of the cluster Hamiltonians, whose kinetic part for the relative motion is $e^{-2\theta}$ times a positive operator. Since $U(\theta)$ is unitary for real $\theta$, the isolated eigenvalues are locally constant in $\operatorname{Re}\theta$ and hence, by analyticity, depend only on $\operatorname{Im}\theta$. For dilation-analytic vectors, $\langle f,(H-z)^{-1}g\rangle=\langle f(\bar{\theta}),(H(\theta)-z)^{-1}g(\theta)\rangle$ for $\operatorname{Im}z>0$, and the right side continues meromorphically into the rotated region, giving Parts 3 and 4. Prerequisites are analytic families of type A, the many-body HVZ theorem, Weinberg-van Winter or Hunziker cluster techniques, and density of dilation-analytic vectors.

## Sources

- J. Aguilar, J. M. Combes, A class of analytic perturbations for one-body Schrodinger Hamiltonians, Commun. Math. Phys. 22, 269-279 (1971): [doi:10.1007/BF01877510](https://doi.org/10.1007/BF01877510)
- E. Balslev, J. M. Combes, Spectral properties of many-body Schrodinger operators with dilatation-analytic interactions, Commun. Math. Phys. 22, 280-294 (1971): [doi:10.1007/BF01877511](https://doi.org/10.1007/BF01877511)
