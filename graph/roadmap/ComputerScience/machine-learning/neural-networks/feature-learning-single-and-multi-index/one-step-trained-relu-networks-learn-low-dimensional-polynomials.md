# One-step-trained two-layer ReLU networks learn low-dimensional polynomials from about d²r + dr^p samples

A two-layer ReLU network of width $m$ trained by Damian, Lee and Soltanolkotabi's Algorithm 1 (one weight-decayed first-layer gradient step, redrawn biases, and weight-decayed gradient descent on the second layer) learns a degree-$p$ polynomial of Gaussian inputs that depends on an $r$-dimensional subspace and has a nondegenerate expected Hessian, with excess $L^1$ loss $\tilde{O}(\sqrt{d r^p \kappa^{2p}/n} + \sqrt{r^p \kappa^{2p}/m} + n^{-1/4})$ once $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$.

**Data and target.** Let $d \ge r \ge 1$, $n \ge 1$ and $p \ge 1$ be integers, let $m$ be an even integer, and let $\varsigma \ge 0$. Let $f^* : \mathbb{R}^d \to \mathbb{R}$ be a polynomial of degree $p$ with $\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}[f^*(x)^2] = 1$ such that

- (Assumption 1) $f^*(x) = g(\langle x, u_1 \rangle, \dots, \langle x, u_r \rangle)$ for all $x \in \mathbb{R}^d$, for some $g : \mathbb{R}^r \to \mathbb{R}$ and linearly independent $u_1, \dots, u_r \in \mathbb{R}^d$;
- (Assumption 2) the expected Hessian $H = \mathbb{E}_x[\nabla^2 f^*(x)]$ has rank $r$.

Let $\kappa = \|H^\dagger\|_{\mathrm{op}} / \sqrt{r}$, where $H^\dagger$ is the pseudo-inverse. The sample is $(x_i, y_i)_{i \le n}$ with $x_i \sim \mathcal{N}(0, I_d)$ and $y_i = f^*(x_i) + \epsilon_i$, $\epsilon_i \sim \mathrm{Unif}\{-\varsigma, \varsigma\}$, all independent, and $(x, y)$ denotes a fresh pair with the same law, independent of the sample. The notation $\tilde{O}$, $\tilde{\Omega}$, $\tilde{\Theta}$ hides constants depending only on $p$ and $\varsigma$ and factors polylogarithmic in $m n d$.

**Statement (Theorem 1).** Train the network $f_\theta(x) = a^\top \sigma(Wx + b)$, $\sigma(t) = \max(0, t)$, of width $m$ from the symmetric initialization by [Algorithm 1](one-step-feature-training-of-two-layer-relu-networks.md) with $\eta_1 = \sqrt{d/\iota^3}$, where $\iota = C_\iota\log(nmd)$ as in [the fit on the sample](small-norm-second-layer-fits-target-after-one-step.md), $\lambda_1 = \eta_1^{-1}$, and $\eta_t = \eta$, $\lambda_t = \lambda$ for $t \ge 2$. Assume $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$ and $d \ge \tilde{\Omega}(\kappa r^{3/2})$. Then there exists $\lambda$ such that, if $\eta$ is sufficiently small and $T = \tilde{\Theta}(\eta^{-1} \lambda^{-1})$, then with probability at least $0.99$ the prediction function $\hat f(x) = \alpha + \beta \cdot x + f_{\theta^{(T)}}(x)$ that Algorithm 1 returns, with the linear term $\alpha + \beta \cdot x$ of its first step restored, satisfies

$$
\mathbb{E}_{x, y}\bigl|\hat f(x) - y\bigr| - \varsigma \le \tilde{O}\left(\sqrt{\frac{d \, r^p \kappa^{2p}}{n}} + \sqrt{\frac{r^p \kappa^{2p}}{m}} + \frac{1}{n^{1/4}}\right),
$$

where $f_{\theta^{(T)}}$ is the trained network without the linear term. The left side is the excess population loss of $\hat f$ in $L^1$. An upper bound on $\eta_1$ alone would not do: with $\eta_1 = e^{-d}$, $m = d^2$ and $n = d^4$, every unit keeps one sign on the ball of radius $2\sqrt d$ with high probability, so $\hat f$ is affine there.

## Remarks

Damian, Lee and Soltanolkotabi compare three sample sizes. By Theorem 1, for fixed $\kappa$ and whatever the degree of $f^*$, about $d r^p + d^2 r$ samples and a width of about $r^p$ suffice (Section 3, after Theorem 1). Resampling the data after the first step lowers the sample size to about $d^2 r + r^p$ (their Theorem 3, announced there). Methods with fixed features, such as random features or the neural tangent kernel, need about $d^p$ samples for general degree-$p$ polynomials (Section 1, item 2 of the contributions).

## Expansion

A complete expansion adds, from a source that settles it, a page for a uniform deviation bound for the absolute loss $|f(x) - y|$ over width-$m$ two-layer ReLU networks with $\|a\|_2 \le B_a$, $\|w_j\| \le B_w$ and biases fixed independently of the sample, on Gaussian inputs, and links it under "Proof depends on". An existing bound to build on is [Rademacher complexity of path-norm balls of two-layer ReLU networks with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/rademacher-complexity-path-norm-ball-bia.md). The folder is at its limit of 24 pages, so the new page goes in a subfolder.

## Depends on

- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Proof depends on

- [After one gradient step, a small-norm second layer fits the target on the sample](small-norm-second-layer-fits-target-after-one-step.md)
- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)

## Informally uses

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md): the source bounds the generalization gap of the absolute loss through the Rademacher complexity of the network class (Lemma 49).
- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md): the second-layer updates are gradient descent on the ridge objective.

## Proof outline

1. **The first step finds the subspace.** After one step from the symmetric initialization, each first-layer weight is a multiple of $g_n(\bar w_j) = \frac{H \bar w_j}{\sqrt{2\pi}} + (\text{small error})$ with $\bar w_j = w_j/\|w_j\|$, so the features point approximately into the principal subspace, and their moments cover all symmetric tensors on it ([One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md), [One-step ReLU features cover the symmetric tensors of the principal subspace](one-step-relu-features-cover-principal-subspace-tensors.md)).
2. **A good small-norm head exists.** The second layer is trained on the residual labels of Algorithm 1, so the comparison needs a head that fits the residual target $f^*(x) - \alpha - \beta \cdot x$ on the sample, with high probability and with $\|a^*\|_2^2 \lesssim r^p \kappa^{2p} \iota^{6p} / m$. The linked lemma gives such a head for $f^*$ itself; the two targets differ, for the noiseless $f^* = x_1^2/\sqrt3$ by about $1/\sqrt3$, so the version for the residual still has to be supplied. A bound on the label noise that is uniform over the heads considered is open here too: a head fitted to the sample need not be independent of the noise, and a fitting error $-\delta \epsilon$ gives a cross term linear in $\delta$, so Hoeffding's inequality for a fixed function does not apply. Given both, $\mathcal{L}(a^*, W^{(1)}, b^{(1)}) - \varsigma^2 \lesssim r^p \kappa^{2p} \iota^{6p+1} / m + \sqrt{\iota / n}$ (Lemmas 25 and 26 of the source). One may assume $n \ge C d^2 r \kappa^2 \iota^{p+1}$ and $m \ge r^p \kappa^{2p} \iota^{6p+1}$; otherwise let $\lambda \to \infty$: the fitted head tends to zero, and the predictor retains the linear part $\alpha + \beta \cdot x$ of Algorithm 1.
3. **Ridge regression on the head.** By the equivalence of ridge regression and norm-constrained least squares, some $\lambda \in [0, \infty]$, with $\lambda \to \infty$ when the radius $\|a^*\|$ is zero, makes the ridge minimizer $a^{(\infty)}$ satisfy $\mathcal{L}(a^{(\infty)}, W^{(1)}, b^{(1)}) \le \mathcal{L}(a^*, W^{(1)}, b^{(1)})$ and $\|a^{(\infty)}\| \le \|a^*\|$, and a number $T$ of gradient descent steps of order $\eta^{-1} \lambda^{-1}$ times the logarithm of the inverse tolerance approximates $a^{(\infty)}$ to that tolerance when $0 < \lambda < \infty$. If only the endpoint $\lambda = 0$ works, as when the target is fitted exactly only without penalty, approximate it by a small $\lambda > 0$.
4. **Generalization.** The source bounds the gap between the empirical and population $L^1$ losses over the class $\{f_\theta : \|a\|_2 \le \|a^*\|, \|w_j\| \le 1\}$ by $\tilde{O}(\sqrt{d r^p \kappa^{2p} / n})$ through a Rademacher complexity bound (Lemma 49, Appendix A.3), and controls the empirical $L^1$ loss by the empirical squared loss from step 3.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Sections 1, 2 and 3 (Assumptions 1 and 2, Algorithm 1, Theorem 1), Section 5.1, and Appendix A.3 (Lemma 26 and the proof of Theorem 1). <https://proceedings.mlr.press/v178/damian22a.html>
