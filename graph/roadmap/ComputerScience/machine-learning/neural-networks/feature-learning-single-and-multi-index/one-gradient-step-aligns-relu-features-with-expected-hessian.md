# One gradient step aligns ReLU features with the expected Hessian

After the linear fit is removed, one weight-decayed gradient step from the symmetric initialization moves each first-layer weight $w$ of a two-layer ReLU network to a multiple of $g_n(w)$, the average of $y_i x_i \mathbf{1}[w \cdot x_i \ge 0]$ over the sample with the linear fit removed from the labels $y_i$, and for a low-degree polynomial target with low-dimensional dependence $g_n(w)$ equals $Hw / \sqrt{2\pi}$ up to small errors, where $H$ is the expected Hessian of the target.

**Setting.** Let $d \ge 1$, $n \ge 1$ and $p \ge 0$ be integers and $\varsigma \ge 0$. Let $f^* : \mathbb{R}^d \to \mathbb{R}$ be a polynomial of degree $p$ with $\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}[f^*(x)^2] = 1$, and let $C_k = \mathbb{E}_x[\nabla^k f^*(x)]$ be its expected $k$-th derivative, a symmetric $k$-tensor on $\mathbb{R}^d$ ($C_k = 0$ for $k > p$); write $H = C_2 = \mathbb{E}_x[\nabla^2 f^*(x)]$. For a symmetric $k$-tensor $T$ and $j \le k$, $T(w^{\otimes j})$ denotes the $(k-j)$-tensor obtained by contracting $j$ slots with $w$. Draw the sample $x_i \sim \mathcal{N}(0, I_d)$ and $y_i = f^*(x_i) + \epsilon_i$ with $\epsilon_i \sim \mathrm{Unif}\{-\varsigma, \varsigma\}$, all independent, $i = 1, \dots, n$. Let $\alpha = \frac{1}{n} \sum_i y_i$ and $\beta = \frac{1}{n} \sum_i y_i x_i$ be the preprocessing statistics of [Algorithm 1](one-step-feature-training-of-two-layer-relu-networks.md), let $\hat f^*(x) = f^*(x) - \alpha - \beta \cdot x$, and for a unit vector $w \in \mathbb{R}^d$ define

$$
g(w) = \mathbb{E}_x\bigl[\hat f^*(x) \, x \, \sigma'(w \cdot x)\bigr], \qquad g_n(w) = \frac{1}{n} \sum_{i=1}^n \bigl(\hat f^*(x_i) + \epsilon_i\bigr) x_i \, \sigma'(w \cdot x_i),
$$

where $\sigma'(t) = \mathbf{1}[t \ge 0]$ and, in $g$, $x \sim \mathcal{N}(0, I_d)$ is independent of the sample while $\alpha, \beta$ are held fixed. Let $c_j = \mathbb{E}_{Z \sim \mathcal{N}(0,1)}[\sigma(Z) \mathrm{He}_j(Z)]$ be the Hermite coefficients of $\sigma(t) = \max(0, t)$, so that $\sigma = \sum_{j \ge 0} \frac{c_j}{j!} \mathrm{He}_j$ with the probabilists' Hermite polynomials $\mathrm{He}_j$; explicitly

$$
\sigma(t) = \frac{1}{\sqrt{2\pi}} + \frac{t}{2} + \frac{1}{\sqrt{2\pi}} \sum_{k \ge 1} \frac{(-1)^{k-1}}{k! \, 2^k (2k - 1)} \mathrm{He}_{2k}(t),
$$

so $c_0 = c_2 = \frac{1}{\sqrt{2\pi}}$, $c_1 = \frac{1}{2}$ and $c_j = 0$ for odd $j \ge 3$.

**High probability.** Let $\iota = C_\iota \log(nmd)$ for a sufficiently large constant $C_\iota$, where $m$ is the network width, and assume $\iota \le c d$ for a sufficiently small absolute constant $c$. An event holds *with high probability* if its probability is at least $1 - \mathrm{poly}(n, m, d) e^{-\iota}$ for a polynomial that does not depend on $C_\iota$ (Definition 7). In the $O(\cdot)$ bounds below the constants depend only on $p$ and $\varsigma$.

**Statement.**

1. **The first step (Appendix A.1.4).** In Algorithm 1 run on this sample with width $m$, symmetric initialization and $\lambda_1 = \eta_1^{-1}$, each first-layer weight after the step is $w_j^{(1)} = 2 \eta_1 a_j \, g_n(w_j / \|w_j\|)$.
2. **Hermite expansion (proof of Lemma 13).** For every unit vector $w$,

    $$
    g(w) = \frac{C_1 - \beta}{2} + \frac{w (C_0 - \alpha)}{\sqrt{2\pi}} + \frac{H w}{\sqrt{2\pi}} + \sum_{k \ge 2} \frac{c_{2k} \, C_{2k}(w^{\otimes 2k - 1})}{(2k - 1)!} + w \sum_{k \ge 1} \frac{c_{2k+2} \, C_{2k}(w^{\otimes 2k})}{(2k)!},
    $$

    where the sums are finite since $C_k = 0$ for $k > p$.
3. **Alignment with the expected Hessian (Lemma 13 and Corollary 14).** Suppose moreover that $n \ge d\,\iota^{p+1}$ and that $f^*$ depends only on the projection of $x$ onto an $r$-dimensional subspace $S^* \subseteq \mathbb{R}^d$. For $w$ drawn uniformly from the unit sphere $S^{d-1}$, independently of the sample, with high probability

    $$
    g(w) = \frac{H w}{\sqrt{2\pi}} + O\left(\sqrt{\frac{d \, \iota^{p+1}}{n}} + \sqrt{\frac{r \iota^2}{d^2}}\right) \quad \text{and} \quad g_n(w) = \frac{H w}{\sqrt{2\pi}} + O\left(\sqrt{\frac{d \, \iota^{p+1}}{n}} + \sqrt{\frac{r \iota^2}{d^2}}\right),
    $$

    with the error terms bounding Euclidean norms. Some lower bound on $n$ is needed: for $n = 1$, $p = 0$, $f^* = 1$ and no noise, $\|g_n(w)\| = \|x_1\|^3$ on the half-space $w \cdot x_1 \ge 0$, far more than $\sqrt d$.

## Depends on

- [One-step feature training of a two-layer ReLU network](one-step-feature-training-of-two-layer-relu-networks.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Stein's lemma, coordinate form](../../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sub-mul-pi-gaussian-real.md)
- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof outline

Item 1: at the symmetric initialization $f_{\theta^{(0)}} = 0$ and $b^{(0)} = 0$, so $\nabla_{w_j} \mathcal{L}(\theta^{(0)}) = -\frac{2 a_j}{n} \sum_i (\hat f^*(x_i) + \epsilon_i) x_i \sigma'(w_j \cdot x_i) = -2 a_j g_n(w_j / \|w_j\|)$, and $\lambda_1 = \eta_1^{-1}$ cancels $W^{(0)}$. Item 2: integrate by parts on the half-space $\{w \cdot x \ge 0\}$ (Stein's lemma in the directions orthogonal to $w$, and along $w$ an integration by parts with a boundary term, since $\sigma'$ jumps there and $\sigma''$ is a point mass at $0$). This gives $g(w) = \mathbb{E}_x[\nabla \hat f^*(x) \sigma'(w \cdot x)] + \frac{w}{\sqrt{2\pi}} \, \mathbb{E}_x[\hat f^*(x) \mid w \cdot x = 0]$, whose second term is not zero for $\hat f^* = 1$, and expanding $\sigma' = \sum_k \frac{c_{k+1}}{k!} \mathrm{He}_k$ and using the orthogonality of Hermite polynomials turns each term into contractions of $\mathbb{E}_x[\nabla^k \hat f^*(x)]$, which equal $C_k$ for $k \ge 2$, $C_1 - \beta$ for $k = 1$ and $C_0 - \alpha$ for $k = 0$. Item 3: the terms with $k \ge 2$ are $O(\sqrt{r \iota^2 / d^2})$ with high probability over $w$ because $C_k$ is supported on $S^*$ (Lemma 46), the concentration of $\alpha$ and $\beta$ around $C_0$ and $C_1$ (Lemma 10) bounds the first two terms by $O(\sqrt{d \iota^{p+1}/n})$, and a uniform concentration bound $\sup_w \|g(w) - g_n(w)\| \lesssim \sqrt{d \iota^{p+1} / n}$ (Corollary 34) transfers the bound to $g_n$.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Section 5.1, Appendix A.1 (Definitions 7, 11 and 12, Lemma 13 and its proof, Corollary 14). <https://proceedings.mlr.press/v178/damian22a.html>
