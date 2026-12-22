# Eldan–Shamir radial depth separation between two and three layers

In high dimension $d$, there exists a bounded function computed by a polynomial-width 3-layer network, close in $L^2(\mu)$ to a compactly supported radial target, that every 2-layer network requires width $\Omega(e^{cd})$ to approximate to constant $L^2(\mu)$ error.

Let $\sigma : \mathbb{R} \to \mathbb{R}$ be a measurable activation satisfying the polynomial-growth and univariate universal-approximation assumptions of Eldan and Shamir (which include ReLU, sigmoid, and threshold activations), with activation-dependent constant $c_\sigma > 0$.

There exist universal constants $c, C > 0$ such that for every sufficiently large integer $d \ge 1$, there exist a Borel probability measure $\mu$ on $\mathbb{R}^d$ (with a radial density decaying polynomially in $\|x\|_2$) and a function $g : \mathbb{R}^d \to [-2, 2]$ satisfying:

1. **Three-layer representability.** $g$ is computed by a 3-layer feedforward network (two hidden layers) with activation $\sigma$ and width at most $C c_\sigma d^{19/4}$, and it approximates in $L^2(\mu)$ a radial target supported on $\{x \in \mathbb{R}^d : \|x\|_2 \le C \sqrt{d}\}$, as in the proof of Eldan and Shamir.
2. **Two-layer exponential lower bound.** Every 2-layer network (one hidden layer) $f(x) = \sum_{j=1}^m a_j \sigma(\langle w_j, x \rangle + b_j) + a_0$ with width $m \le c e^{c d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(f(x) - g(x)\bigr)^2 \, d\mu(x) \ge c.
    $$

## Remarks

- Theorem 1 of Eldan and Shamir, as printed, says that $g$ takes values in $[-2, +2]$, vanishes outside $\{x : \|x\| \le C\sqrt{d}\}$, and is computed by a network with 3 layers and width $C c_\sigma d^{19/4}$. This page places the support on the radial target that the network approximates, as in their proof.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Depth separation for ReLU networks](../oscillation-lower-bound-for-iterated-tent-maps/depth-separation.md)

## Expansion

- Define, for an activation function $\sigma$, Assumption 1 with constant $c_\sigma\ge1$: for every $L$-Lipschitz $f\colon\mathbb R\to\mathbb R$ constant outside $[-R,R]$ and every $\delta>0$ there are $w\le c_\sigma RL/\delta$ and scalars $a,\alpha_i,\beta_i,\gamma_i$ with $\sup_x|f(x)-a-\sum_{i=1}^w\alpha_i\sigma(\beta_ix-\gamma_i)|\le\delta$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Assumption 1).
- Define $R_d$ by $\operatorname{vol}(R_dB_d)=1$, the function $\varphi$ as the Fourier transform of $\mathbb 1\{w\in R_dB_d\}$, and the probability measure $\mu$ on $\mathbb R^d$ with density $\varphi^2$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Section 4.1).
- Define, for constants $\alpha\ge1$ and $N$, the intervals $\Delta_i=[(1+\frac{i-1}N)\alpha\sqrt d,(1+\frac iN)\alpha\sqrt d]$ for $i=1,\dots,N$, $\Delta_i$ good when $J_{d/2}^2(2\pi R_dx)\ge1/(80\pi R_dx)$ for every $x\in\Delta_i$, $g_i=\mathbb 1_{\Delta_i}$ for good $i$ and $g_i=0$ otherwise, and, for signs $\epsilon_i\in\{-1,+1\}$, $\tilde g(x)=\sum_{i=1}^N\epsilon_ig_i(\|x\|)$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Section 4.1 and Definition 1).
- Prove that $\varphi(x)=(R_d/\|x\|)^{d/2}J_{d/2}(2\pi R_d\|x\|)$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 2).
- Prove that if $d\ge2$, $\alpha\ge c$ and $N\ge c\alpha^{3/2}d^2$ for a large universal constant $c$, then on every good interval $\varphi$ has constant sign and $\sup_{\Delta_i}|\varphi|\le(1+d^{-1/2})\inf_{\Delta_i}|\varphi|$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 3).
- Prove that if $N\ge100\alpha d^{3/2}$, then $\int_{(2R_dB_d)^c}\hat g_i^2\ge\frac12\int_{\mathbb R^d}\hat g_i^2$ for every $i$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 4).
- Prove that if $\alpha\ge C$, $N\ge C\alpha^{3/2}d^2$ and $d>C$ for a universal constant $C$, then $\int_{(2R_dB_d)^c}(\widehat{g_i\varphi})^2\ge\frac14\int_{\mathbb R^d}(\varphi g_i)^2$ for every $i$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 5).
- Prove that if $\alpha\ge c$ and $N\ge c(\alpha d)^{3/2}$ for a large universal constant $c$, then $\int(\sum_{i=1}^N\epsilon_ig_i)^2\varphi^2\ge0.003/\alpha$ for every choice of signs (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 6).
- Prove that if $d\ge2$, then for every choice of signs there is an $N$-Lipschitz function $f$ supported on $[\alpha\sqrt d,2\alpha\sqrt d]$ with range in $[-1,1]$ and $\int(f-\sum_{i=1}^N\epsilon_ig_i)^2\varphi^2\le3/(\alpha^2\sqrt d)$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 7).
- Prove that, for $d>C$ and $N\ge C\alpha^{3/2}d^2$, there are signs $\epsilon_i$ with $\int_{(2R_dB_d)^c}(\widehat{\sum_i\epsilon_ig_i\varphi})^2\ge c$ for a universal constant $c>0$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 8).
- Prove that if $f(x)=\sum_{i=1}^kf_i(\langle x,v_i\rangle)$ with unit vectors $v_i$, $f\varphi\in L_2$ and measurable $f_i$ with $|f_i(x)|\le C(1+|x|^{\alpha})$, then the support of $\widehat{f\varphi}$ is contained in $\bigcup_{i=1}^k(\operatorname{Span}\{v_i\}+R_dB_d)$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Claim 2).
- Prove that if $q$ and $w$ have unit $L_2$ norm, $q$ is supported in $\bigcup_{j=1}^k(\operatorname{Span}\{v_j\}+R_dB_d)$, $w$ is radial and $\int_{2R_dB_d}w^2\le1-\delta$, then $\langle q,w\rangle_{L_2}\le1-\delta/2+ke^{-cd}$ for a universal constant $c>0$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 9).
- Prove that if $d>C$, $\alpha>C$, $N\ge C\alpha^{3/2}d^2$ and $k\le ce^{cd}$ for universal constants $c,C>0$, then there are signs $\epsilon_i$ such that every $f(x)=\sum_{i=1}^kf_i(\langle x,v_i\rangle)$ with unit vectors $v_i$ and measurable $f_i$ with $|f_i(x)|\le C'(1+|x|^\kappa)$ satisfies $\|f-\tilde g\|_{L_2(\mu)}\ge\delta/\alpha$ for a universal constant $\delta>0$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Proposition 1).
- Prove that if $\sigma$ satisfies Assumption 1 and $f$ is $L$-Lipschitz and supported on $[r,R]$ with $r\ge1$, then for every $\delta>0$ some function $g$ expressible by a 3-layer network of width at most $\frac{2c_\sigma d^2R^2L}{\sqrt r\,\delta}+1$ satisfies $\sup_{x\in\mathbb R^d}|g(x)-f(\|x\|)|<\delta$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Lemma 10).
- Prove that there is a universal constant $C$ such that, for $\delta\in(0,1)$, $d\ge C$ and every choice of signs, some function $g$ expressible by a 3-layer network of width at most $\frac{8c_\sigma}\delta\alpha^{3/2}Nd^{11/4}+1$ with range in $[-2,2]$ satisfies $\|g-\sum_{i=1}^N\epsilon_ig_i(\|x\|)\|_{L_2(\mu)}\le\frac{\sqrt3}{\alpha d^{1/4}}+\delta$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, Proposition 2).
- Prove that for $\alpha=C$, $N=\lceil C\alpha^{3/2}d^2\rceil$ and a fixed $\delta\in(0,1)$, the width $\frac{16c_\sigma}\delta\alpha^{3/2}Nd^{11/4}+1$ is at most $C'c_\sigma d^{19/4}$ for a universal constant $C'$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, proof of Theorem 1).
- Prove that if $\|\tilde g-f\|_{L_2(\mu)}\ge\delta_1$ and $\|\tilde g-g\|_{L_2(\mu)}\le\delta_1/2$, then $\|f-g\|_{L_2(\mu)}\ge\delta_1/2$ (Eldan and Shamir, 2016, arXiv:1512.03965v4, proof of Theorem 1).

## Sources

- R. Eldan and O. Shamir, *The power of depth for feedforward neural networks*, Proceedings of the 29th Conference on Learning Theory (COLT 2016), PMLR 49, 907–940, Theorem 1. <https://proceedings.mlr.press/v49/eldan16.html>
- arXiv:1512.03965v4 (2016), read; published as R. Eldan and O. Shamir, *Proceedings of the 29th Conference on Learning Theory* (COLT 2016), PMLR 49, 907–940.
