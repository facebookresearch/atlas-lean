# After one gradient step, a small-norm second layer fits the target on the sample

After the first step of Algorithm 1 and the redrawing of the biases, some second-layer vector $a^*$ with $\|a^*\|_2^2 \lesssim r^p \kappa^{2p} / m$, up to logarithmic factors, makes the two-layer ReLU network fit the polynomial target on the sample to mean squared error about $1/n + r^p \kappa^{2p} / m$.

**Setting.** Let $d \ge r \ge 1$, $n, p \ge 1$ be integers, $m$ an even integer, and $\varsigma \ge 0$. Let $f^*$ be a polynomial of degree $p$ with $\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}[f^*(x)^2] = 1$ satisfying Assumptions 1 and 2, with principal subspace $S^*$ of dimension $r$, expected Hessian $H = \mathbb{E}_x[\nabla^2 f^*(x)]$ of rank $r$ and $\kappa = \|H^\dagger\|_{\mathrm{op}} / \sqrt{r}$, as in [One-step ReLU features cover the symmetric tensors of the principal subspace](one-step-relu-features-cover-principal-subspace-tensors.md). Draw the sample $x_i \sim \mathcal{N}(0, I_d)$, $y_i = f^*(x_i) + \epsilon_i$ with $\epsilon_i \sim \mathrm{Unif}\{-\varsigma, \varsigma\}$, all independent, $i \le n$, and run steps 1–3 of [Algorithm 1](one-step-feature-training-of-two-layer-relu-networks.md) with width $m$, symmetric initialization, $\lambda_1 = \eta_1^{-1}$ and

$$
\eta_1 = \sqrt{\frac{d}{\iota^3}} ,
$$

giving first-layer weights $W^{(1)}$ and redrawn biases $b^{(1)}$. Here $\iota = C_\iota \log(nmd)$, "with high probability" and $\lesssim$ are as in [One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md), and $f_\theta(x) = a^\top \sigma(Wx + b)$ with $\sigma(t) = \max(0, t)$.

**Statement (Lemma 25).** There is a constant $C$ such that, if $n \ge C d^2 r \kappa^2 \iota^{p+1}$, $d \ge C \kappa r^{3/2}$ and $m \ge r^p \kappa^{2p} \iota^{6p+1}$, then with high probability there exists $a^* \in \mathbb{R}^m$ such that, with $\theta^* = (a^*, W^{(1)}, b^{(1)})$,

$$
\frac{1}{n} \sum_{i=1}^n \bigl(f_{\theta^*}(x_i) - f^*(x_i)\bigr)^2 \lesssim \frac{1}{n} + \frac{r^p \kappa^{2p} \iota^{6p+1}}{m} \qquad \text{and} \qquad \|a^*\|_2^2 \lesssim \frac{r^p \kappa^{2p} \iota^{6p}}{m} .
$$

## Depends on

- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)
- [One-step ReLU features cover the symmetric tensors of the principal subspace](one-step-relu-features-cover-principal-subspace-tensors.md)

## Proof depends on

- [One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md)
- [One-step ReLU features cover the symmetric tensors of the principal subspace](one-step-relu-features-cover-principal-subspace-tensors.md)
- [Random ReLU features with Gaussian bias represent monomials on |x| ≤ 1](random-relu-features-with-gaussian-bias-represent-monomials.md)

## Proof outline

1. **Monomials in the features (Corollary 22).** For $0 \le k \le p$ and a coefficient tensor $T$ as in step 3, a symmetric $k$-tensor supported on $S^*$ with $\|T\|_F \lesssim r^{(p-k)/4}$, the function $z_T(w) = \mathrm{Vec}(T)^\top \mathrm{Mat}(\mathbb{E}[g_n(w)^{\otimes 2k}])^\dagger \mathrm{Vec}(g_n(w)^{\otimes k})$ satisfies $\mathbb{E}_w[z_T(w) (g_n(w) \cdot x)^k] = \langle T, x^{\otimes k} \rangle$, with $\mathbb{E}_w[z_T(w)^2] \lesssim (r d \kappa^2)^k \|T\|_F^2$; the identity needs $\mathrm{Vec}(T)$ to lie in the range of the moment matrix. The lower bound on the feature moments, which concerns their projection to $S^*$, does not give this by itself (a rank-one matrix built on $(1, 1)$ is positive after projection to $e_1$, but its range misses $e_1$); it has to be proved separately, and without it the identity is available only for the projected features. The bound on $\mathbb{E}_w[z_T(w)^2]$ needs more than the projection as well: this moment is the quadratic form of the pseudo-inverse of the whole moment matrix at $\mathrm{Vec}(T)$. For $\begin{pmatrix}1&1\\1&1+\varepsilon\end{pmatrix}$ the compression to $e_1$ is $1$, but the first entry of the inverse is $1+1/\varepsilon$. Steps 2 to 4 use this bound, so it has to be supplied too.
2. **An infinite-width fit of each monomial (Lemma 23).** Since $w^{(1)} = 2 \eta_1 a \, g_n(w)$ after the first step, combining $z_T$ with the univariate weights $v_k(a, b)$ that represent $x^k$ on $[-1, 1]$ through $\sigma(ax + b)$ with $b \sim \mathcal{N}(0, 1)$, and truncating to the event that $\eta_1 \|g_n(w)\| \le 1$ and $|2 \eta_1 g_n(w) \cdot x_i| \le 1$ for all $i$ (whose complement has probability $\mathrm{poly}(n, d) e^{-\iota}$ over $w$, by Lemma 16; choose $C_\iota$ large enough to absorb the polynomial factor $r^{(p-k)/4}$ in this truncation tail), gives a weight $h_T(a, w, b)$ whose infinite-width network $\mathbb{E}_{a, w, b}[h_T(a, w, b) \sigma(w^{(1)} \cdot x + b)]$ matches $\langle T, x_i^{\otimes k} \rangle$ to mean squared error $\lesssim 1/n$ on the sample, with $\mathbb{E}[h_T^2] \lesssim r^k \kappa^{2k} \iota^{3k} \|T\|_F^2$ and $\sup |h_T| \lesssim r^k \kappa^{2k} \iota^{6k} \|T\|_F$.
3. **The whole target (Lemma 24).** Write $f^*(x) = \sum_{k \le p} \langle T_k, x^{\otimes k} \rangle$ with $T_k$ supported on $S^*$ and $\|T_k\|_F \lesssim r^{(p-k)/4}$ (Lemma 35), and sum: $h = \sum_k h_{T_k}$ fits $f^*$ on the sample to mean squared error $\lesssim 1/n$, with $\mathbb{E}[h^2] \lesssim r^p \kappa^{2p} \iota^{3p}$ and $\sup |h| \lesssim r^p \kappa^{2p} \iota^{6p}$.
4. **Finite width.** Take $a^*_j = \frac{1}{m} h(a_j, w_j, b_j)$. The network $f_{\theta^*}$ is an average of independent copies over the symmetric pairs of neurons, so Bernstein's inequality bounds its deviation from the infinite-width network by $\sqrt{r^p \kappa^{2p} \iota^{6p+1} / m}$ at each sample point, and a second Bernstein bound gives $\|a^*\|_2^2 \lesssim r^p \kappa^{2p} \iota^{6p} / m$.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Appendix A.2.2 (Corollary 22, Lemma 23, Corollary 24, Lemma 25), Lemma 16 and Lemma 35. <https://proceedings.mlr.press/v178/damian22a.html>
