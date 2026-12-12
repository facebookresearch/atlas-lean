# One-step-trained two-layer ReLU networks learn low-dimensional polynomials from about d²r + dr^p samples

A two-layer ReLU network of width $m$ trained by Damian, Lee and Soltanolkotabi's Algorithm 1 (one weight-decayed first-layer gradient step, redrawn biases, and weight-decayed gradient descent on the second layer) learns a degree-$p$ polynomial of Gaussian inputs that depends on an $r$-dimensional subspace and has a nondegenerate expected Hessian, with excess $L^1$ loss $\tilde{O}(\sqrt{d r^p \kappa^{2p}/n} + \sqrt{r^p \kappa^{2p}/m} + n^{-1/4})$ once $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$.

**Data and target.** Let $d \ge r \ge 1$, $n \ge 1$ and $p \ge 1$ be integers, let $m$ be an even integer, and let $\varsigma \ge 0$. Let $f^* : \mathbb{R}^d \to \mathbb{R}$ be a polynomial of degree $p$ with $\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}[f^*(x)^2] = 1$ such that

- (Assumption 1) $f^*(x) = g(\langle x, u_1 \rangle, \dots, \langle x, u_r \rangle)$ for all $x \in \mathbb{R}^d$, for some $g : \mathbb{R}^r \to \mathbb{R}$ and linearly independent $u_1, \dots, u_r \in \mathbb{R}^d$ (equivalently, $f^*(x) = \tilde g(U^\top x)$ for a matrix $U \in \mathbb{R}^{d \times r}$ with orthonormal columns spanning $\mathrm{span}(u_1, \dots, u_r)$);
- (Assumption 2) the expected Hessian $H = \mathbb{E}_x[\nabla^2 f^*(x)]$ has rank $r$ (so $p \ge 2$).

Let $\kappa = \|H^\dagger\|_{\mathrm{op}} / \sqrt{r}$, where $H^\dagger$ is the pseudo-inverse. The sample is $(x_i, y_i)_{i \le n}$ with $x_i \sim \mathcal{N}(0, I_d)$ and $y_i = f^*(x_i) + \epsilon_i$, $\epsilon_i \sim \mathrm{Unif}\{-\varsigma, \varsigma\}$, all independent, and $(x, y)$ denotes a fresh pair with the same law, independent of the sample. The notation $\tilde{O}$, $\tilde{\Omega}$, $\tilde{\Theta}$ hides constants depending only on $p$ and $\varsigma$ and factors polylogarithmic in $m n d$.

**Statement (Theorem 1).** Train the network $f_\theta(x) = a^\top \sigma(Wx + b)$, $\sigma(t) = \max(0, t)$, of width $m$ from the symmetric initialization by [Algorithm 1](one-step-feature-training-of-two-layer-relu-networks.md) with $\eta_1 = \tilde{O}(\sqrt{d})$, $\lambda_1 = \eta_1^{-1}$, and $\eta_t = \eta$, $\lambda_t = \lambda$ for $t \ge 2$. Assume $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$ and $d \ge \tilde{\Omega}(\kappa r^{3/2})$. Then there exists $\lambda$ such that, if $\eta$ is sufficiently small and $T = \tilde{\Theta}(\eta^{-1} \lambda^{-1})$, then with probability at least $0.99$ the final iterate $\theta^{(T)}$ of Algorithm 1 satisfies

$$
\mathbb{E}_{x, y}\bigl|f_{\theta^{(T)}}(x) - y\bigr| - \varsigma \le \tilde{O}\left(\sqrt{\frac{d \, r^p \kappa^{2p}}{n}} + \sqrt{\frac{r^p \kappa^{2p}}{m}} + \frac{1}{n^{1/4}}\right),
$$

where $f_{\theta^{(T)}}$ is the prediction function that Algorithm 1 returns. Since $\mathbb{E}_{x, y}|f^*(x) - y| = \varsigma$, the left side is the excess population $L^1$ loss.

For fixed $\kappa$, the bound is small once $n \gtrsim d^2 r + d r^p$ and $m \gtrsim r^p$, up to logarithmic factors (Section 3).

## Proof outline

1. **The first step finds the subspace.** After one step from the symmetric initialization, each first-layer weight is a multiple of $g_n(w_j) = \frac{H w_j}{\sqrt{2\pi}} + (\text{small error})$, so the features point into the principal subspace, and their moments cover all symmetric tensors on it ([One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md), [One-step ReLU features cover the symmetric tensors of the principal subspace](one-step-relu-features-cover-principal-subspace-tensors.md)).
2. **A good small-norm head exists.** With high probability some $a^*$ with $\|a^*\|_2^2 \lesssim r^p \kappa^{2p} \iota^{6p} / m$ fits $f^*$ on the sample after the first step, and Hoeffding's inequality for the label noise then gives $\mathcal{L}(a^*, W^{(1)}, b^{(1)}) - \varsigma^2 \lesssim r^p \kappa^{2p} \iota^{6p+1} / m + \sqrt{\iota / n}$ (Lemmas 25 and 26). One may assume $n \ge C d^2 r \kappa^2 \iota^{p+1}$ and $m \ge r^p \kappa^{2p} \iota^{6p+1}$; otherwise $\lambda \to \infty$ returns the zero predictor.
3. **Ridge regression on the head.** By the equivalence of ridge regression and norm-constrained least squares, some $\lambda > 0$ makes the ridge minimizer $a^{(\infty)}$ satisfy $\mathcal{L}(a^{(\infty)}, W^{(1)}, b^{(1)}) \le \mathcal{L}(a^*, W^{(1)}, b^{(1)})$ and $\|a^{(\infty)}\| \le \|a^*\|$, and $T = \tilde{\Theta}(\eta^{-1} \lambda^{-1})$ steps of gradient descent approximate $a^{(\infty)}$ to arbitrary accuracy.
4. **Generalization.** The source bounds the gap between the empirical and population $L^1$ losses over the class $\{f_\theta : \|a\|_2 \le \|a^*\|, \|w_j\| \le 1\}$ by $\tilde{O}(\sqrt{d r^p \kappa^{2p} / n})$ through a Rademacher complexity bound for width-$m$ networks, $\mathcal{R}_n \le 2 B_a B_w \sqrt{md/n}$ for $\|a\|_2 \le B_a$ and $\|w_j\| \le B_w$ (Lemma 49), and controls the empirical $L^1$ loss by the empirical squared loss from step 3. Lemma 49 does not hold as stated: its class leaves the biases $b$ free, so the supremum over the class is infinite (let $b_j \to \infty$), and the last step of its proof, a contraction, drops the biases. Corrected step, derived here: keep the biases fixed at the redrawn values $b^{(1)}$, which are independent of the sample and satisfy $\max_j |b_j| \lesssim \sqrt{\iota}$ with high probability, and write $\sigma(w_j \cdot x + b_j) = [\sigma(w_j \cdot x + b_j) - \sigma(b_j)] + \sigma(b_j)$. The constant parts $\sigma(b_j)$ add at most $B_a \sqrt{m} \max_j |b_j| / \sqrt{n} \lesssim B_a \sqrt{m \iota / n}$ to the Rademacher complexity, which is below $B_a \sqrt{md/n}$ since $\iota \le c d$; the remaining parts vanish at $w_j \cdot x = 0$ and are $1$-Lipschitz in $w_j \cdot x$, the form a contraction argument needs. The lemma that settles this step is named under Expansion.

## Remarks

The source's claims beyond the statement above.

- "We show in Theorem 3 that by resampling the data after the first step, the sample complexity can be further reduced to $d^2 r + r^p$, dropping a factor of $d$ from the second term." (Section 3, after Theorem 1)
- "This contrasts with the lower bound for random features/NTK methods which require $d^p$ samples to learn any degree $p$ polynomial." (Section 1, item 2 of the contributions). For a fixed-kernel lower bound, see [Fixed-kernel lower bound for high-dimensional spherical targets](fixed-kernel-lower-bound-for-single-index-models.md).

## Expansion

A complete expansion adds a planned lemma for the corrected generalization step and links it under "Proof depends on": for a width-$m$ ReLU network $f_{(a, W, b)}$ on Gaussian inputs, with biases $b$ fixed independently of the sample, $\|a\|_2 \le B_a$ and $\|w_j\| \le B_w$, a bound on the Rademacher complexity of the order of $B_a (B_w \sqrt{d} + \max_j |b_j|) \sqrt{m / n}$, together with the uniform deviation bound for the absolute loss $|f(x) - y|$ that the proof of Theorem 1 uses (the inputs are unbounded, so the bounded-class Rademacher bound does not apply directly). The folder is at its limit of 24 pages, so the new page goes in a subfolder.

## Depends on

- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Proof depends on

- [After one gradient step, a small-norm second layer fits the target on the sample](small-norm-second-layer-fits-target-after-one-step.md)
- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)

## Informally uses

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md): the source bounds the generalization gap of the absolute loss through the Rademacher complexity of the network class (Lemma 49) without spelling out the generalization bound it applies.
- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md): the second-layer updates are gradient descent on the ridge objective.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Sections 1, 2 and 3 (Assumptions 1 and 2, Algorithm 1, Theorem 1), Section 5.1, and Appendix A.3 (Lemma 26 and the proof of Theorem 1). <https://proceedings.mlr.press/v178/damian22a.html>
