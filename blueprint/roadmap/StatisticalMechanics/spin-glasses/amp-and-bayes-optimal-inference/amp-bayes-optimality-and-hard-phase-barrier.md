# AMP Bayes-optimality and the spinodal hard-phase barrier

The fixed points of Bayes-optimal AMP state evolution coincide identically with the stationary points of the replica-symmetric potential; AMP achieves the information-theoretic MMSE in the easy phase but gets trapped at a strictly suboptimal metastable fixed point in the hard phase.

Consider rank-one symmetric spiked Wigner estimation $Y = \sqrt{\lambda / N}\, X^*(X^*)^\top + Z$ with unit-variance symmetric Gaussian noise ($Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$, $Z_{ii} \sim \mathcal{N}(0, 2)$) and i.i.d. prior $P_X$ of second moment $\rho > 0$ (and analogously high-dimensional GLMs with Generalized AMP). Rescaling $Y / \sqrt{N} = \frac{\sqrt{\lambda}}{N} X^*(X^*)^\top + W$ ($W = Z / \sqrt{N} \sim \mathrm{GOE}(N)$), instantiate symmetric AMP $x^{t+1} = (Y / \sqrt{N}) f_t(x^t) - b_t f_{t-1}(x^{t-1})$ with the *Bayes-optimal denoiser* $f_t(x) := \eta_{\mathrm{MMSE}}(x; \lambda, q_t) := \mathbb{E}[X \mid \sqrt{\lambda}\, q_t X + \sqrt{q_t}\, \widetilde{Z} = x]$ (effective scalar channel SNR $\lambda q_t$), where the scalar state-evolution overlap sequence $(q_t)_{t \ge 0}$ obeys

$$
q_{t + 1} = F_\lambda(q_t) := \rho - \operatorname{MMSE}_{P_X}(\lambda q_t) = \mathbb{E}\Bigl[\mathbb{E}\bigl[X \mid \sqrt{\lambda q_t}\, X + \widetilde{Z}\bigr]^2\Bigr], \qquad q_0 = \varepsilon > 0
$$

(initialized with an arbitrarily small positive overlap or spectral initialization above the BBP threshold).

**Theorem (Montanari–Venkataramanan, 2021; Barbier–Macris, 2019; Feng–Venkataramanan–Rush–Samworth, 2022).**

1. (Stationary-point correspondence.) The map $q \mapsto F_\lambda(q)$ is continuous and nondecreasing on $[0, \rho]$, and its fixed points $q = F_\lambda(q)$ coincide **identically** with the stationary points of the replica-symmetric mutual-information potential $i_{\mathrm{RS}}(q; \lambda) = \frac{\lambda}{4}(\rho - q)^2 + I_{P_X}(\lambda q)$:

$$
\frac{\partial}{\partial q}\, i_{\mathrm{RS}}(q; \lambda) = \frac{\lambda}{2}\bigl(q - F_\lambda(q)\bigr) = 0 \qquad \Longleftrightarrow \qquad q = F_\lambda(q).
$$

2. (Monotone convergence to the smallest fixed point.) Starting from $q_0 \downarrow 0^+$, the state-evolution iterates $q_t$ increase monotonically to $q_{\mathrm{AMP}}(\lambda) := \inf\{q \in (0, \rho] : q = F_\lambda(q)\}$ (with $q_{\mathrm{AMP}}(\lambda) = 0$ if $F_\lambda(q) < q$ for all small $q > 0$, i.e. below the BBP stability threshold $\lambda \rho^2 \le 1$ for zero-mean priors). By Bayati–Montanari state evolution, the AMP estimator $\hat{X}^{(t)} = f_t(x^t)$ achieves asymptotic matrix MSE $\lim_{t \to \infty} \lim_{N \to \infty} N^{-2} \mathbb{E}[\|X^*(X^*)^\top - \hat{X}^{(t)}(\hat{X}^{(t)})^\top\|_F^2] = \rho^2 - q_{\mathrm{AMP}}(\lambda)^2$.

3. (Easy phase vs. statistical-to-computational hard phase.) Let $q_{\mathrm{IT}}(\lambda) \in \arg\min_{q \in [0, \rho]} i_{\mathrm{RS}}(q; \lambda)$ denote the information-theoretic Bayes-optimal overlap:
   - (*Bayes-optimal / easy phase*): whenever $q_{\mathrm{AMP}}(\lambda) = q_{\mathrm{IT}}(\lambda)$, AMP attains the exact information-theoretic Bayes-optimal MMSE $\rho^2 - q_{\mathrm{IT}}(\lambda)^2$;
   - (*Hard / spinodal phase*): when $i_{\mathrm{RS}}(\cdot; \lambda)$ has a local minimizer $q_{\mathrm{AMP}}(\lambda) < q_{\mathrm{IT}}(\lambda)$ strictly separated from the global minimizer $q_{\mathrm{IT}}(\lambda)$ (for example, sparse Rademacher priors $P_X = (1 - \epsilon)\delta_0 + \frac{\epsilon}{2}(\delta_{1/\sqrt{\epsilon}} + \delta_{-1/\sqrt{\epsilon}})$ for sufficiently small sparsity $\epsilon < \epsilon_c$, where the information-theoretic threshold $\lambda_{\mathrm{IT}}(\epsilon) < 1$ lies strictly below the BBP/AMP algorithmic threshold $\lambda_{\mathrm{AMP}} = 1$), AMP gets trapped at $q_{\mathrm{AMP}}(\lambda)$ with strictly suboptimal MSE $\rho^2 - q_{\mathrm{AMP}}(\lambda)^2 > \rho^2 - q_{\mathrm{IT}}(\lambda)^2$.

## Depends on

- [Bayati–Montanari state evolution theorem for AMP](bayati-montanari-amp-state-evolution.md): Bayati–Montanari state evolution tracking the empirical law of AMP iterates
- [Replica-symmetric mutual information formula for rank-one matrix estimation](rank-one-matrix-estimation-replica-formula.md): replica-symmetric mutual-information potential $i_{\mathrm{RS}}(q; \lambda)$ and Bayes-optimal MMSE $\rho^2 - q_{\mathrm{IT}}^2$
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): I-MMSE identity $I'_{P_X}(\gamma) = \frac{1}{2}\operatorname{MMSE}_{P_X}(\gamma)$ equating stationarity with $q = F_\lambda(q)$
- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): BBP spectral initialization threshold $\lambda = 1$ for zero-mean unit-variance priors

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): differentiating $i_{\mathrm{RS}}(q; \lambda)$ to obtain $\frac{\lambda}{2}(q - F_\lambda(q))$
- [Bayati–Montanari state evolution theorem for AMP](bayati-montanari-amp-state-evolution.md): identifying the limiting MSE of Bayes-optimal AMP with $\rho^2 - q_t^2$
- [Replica-symmetric mutual information formula for rank-one matrix estimation](rank-one-matrix-estimation-replica-formula.md): comparing $q_{\mathrm{AMP}}(\lambda)$ with the global minimizer $q_{\mathrm{IT}}(\lambda)$

## Background

- [Bayes-optimal free energy and MMSE of high-dimensional generalized linear models](generalized-linear-model-bayes-optimal-free-energy.md): analogous GAMP optimality and hard-phase barrier in generalized linear models
- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md): low-degree polynomial barrier at $\lambda = 1$ matching the AMP hard-phase threshold

## Sources

- A. Montanari and R. Venkataramanan, "Estimation of low-rank matrices via approximate message passing", *The Annals of Statistics* 49 (2021), 321–345, Theorems 2.1 and 2.3, [doi:10.1214/20-AOS1958](https://doi.org/10.1214/20-AOS1958).
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, §4, [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, §1.3, [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
