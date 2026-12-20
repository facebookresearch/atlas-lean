# Implicit max-margin bias of gradient flow on homogeneous networks

For an $L$-positively homogeneous neural network trained with logistic or exponential loss, once gradient flow achieves training loss below $\log 2$, normalized parameters converge in direction to KKT points of the $\ell_2$ max-margin problem.

Let $\Phi(\theta; x)$ be a neural network map that is positively $L$-homogeneous in its parameters $\theta \in \mathbb{R}^p$ for some $L > 0$: $\Phi(c \theta; x) = c^L \Phi(\theta; x)$ for all $c > 0$ and all $x$, and locally Lipschitz (definable in an o-minimal structure, such as ReLU networks without bias or with homogeneous bias parameterization).

Let $S = \{(x_i, y_i)\}_{i=1}^n$ be a binary dataset, let $\mathcal{L}(\theta) = \sum_{i=1}^n \ell(y_i \Phi(\theta; x_i))$ with logistic loss $\ell(z) = \log(1 + e^{-z})$ (or exponential loss $e^{-z}$), and let $\theta(t)$ be a Clarke-subdifferential gradient flow trajectory $\dot{\theta}(t) \in -\partial^\circ \mathcal{L}(\theta(t))$.

Suppose there exists a time $t_0 \ge 0$ such that $\mathcal{L}(\theta(t_0)) < \ell(0)$ (so all training examples are correctly classified at $t_0$). Then:

1. $\mathcal{L}(\theta(t)) \to 0$ and $\|\theta(t)\|_2 \to +\infty$ as $t \to +\infty$;
2. the smoothed normalized margin is nondecreasing for $t \ge t_0$;
3. every limit point $\bar{\theta}$ of $\theta(t) / \|\theta(t)\|_2$ as $t \to +\infty$ is, up to positive rescaling, a Karush–Kuhn–Tucker (KKT) point of the nonconvex minimum-norm margin problem

    $$
    \min_{\theta \in \mathbb{R}^p} \frac{1}{2} \|\theta\|_2^2 \quad \text{subject to} \quad y_i \Phi(\theta; x_i) \ge 1 \;\; (i = 1, \dots, n).
    $$

## Depends on

- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)

## Proof depends on

- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)
- [Implicit bias of GD on separable logistic regression](../implicit-bias-of-gd-on-separable-logistic-regression.md)

## Expansion

- Define, for the dataset $\{(x_n,y_n)\}_{n=1}^N$, the margins $q_n(\theta)=y_n\Phi(\theta;x_n)$ and $q_{\min}(\theta)=\min_nq_n(\theta)$, $\rho=\|\theta\|_2$, $\hat\theta=\theta/\rho$, the loss $\mathcal L(\theta)=\sum_{n=1}^N\ell(q_n(\theta))$ with $\ell=e^{-f}$, $g$ the inverse of $f$ on $[b_f,\infty)$, the normalized margin $\bar\gamma(\theta)=q_{\min}(\theta)/\rho^L$ and the smoothed normalized margin $\tilde\gamma(\theta)=\ell^{-1}(\mathcal L(\theta))/\rho^L=g(\log\frac1{\mathcal L(\theta)})/\rho^L$ (Lyu and Li, 2020, arXiv:1906.05890v4, Section 4.2, Appendix A.1 (B3), Definition A.3 and Appendix B).
- Prove that for the logistic loss the function $f(q)=-\log\log(1+e^{-q})$ is $C^1$ (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, proof of Remark A.2).
- Prove that for the logistic loss $\ell(q)=\log(1+e^{-q})$ the function $f(q)=-\log\log(1+e^{-q})$ satisfies $f'(q)>0$ for all $q$, and $f'(q)q$ is strictly increasing on $\mathbb R$ (Lyu and Li, 2020, arXiv:1906.05890v4, proof of Remark A.2).
- Prove that for the logistic loss $f'(q)q\to+\infty$ as $q\to+\infty$ (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, proof of Remark A.2).
- Prove that for the logistic loss, with $b_f=0$, there are $b_g\ge2f(0)$ and $K\ge1$ with $g'(x)\le Kg'(\vartheta x)$ and $f'(y)\le Kf'(\vartheta y)$ for all $x>b_g$, $y>g(b_g)$ and $\vartheta\in[\frac12,1)$ (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, proof of Remark A.2).
- Prove that for the exponential loss $\ell(q)=e^{-q}$, with $f(q)=q$, $g(q)=q$ and $b_f=0$, assumption (B3) holds (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, Remark A.1).
- Prove that if $F\colon\mathbb R^d\to\mathbb R$ is locally Lipschitz, admits a chain rule and is $k$-homogeneous, then $\partial^\circ F(\alpha x)=\alpha^{k-1}\partial^\circ F(x)$ for all $x$ and $\alpha>0$ (Lyu and Li, 2020, arXiv:1906.05890v4, Theorem B.2(a)).
- Prove that if $F\colon\mathbb R^d\to\mathbb R$ is locally Lipschitz, admits a chain rule and is $k$-homogeneous, then $\langle x,h\rangle=kF(x)$ for all $x$ and all $h\in\partial^\circ F(x)$ (Lyu and Li, 2020, arXiv:1906.05890v4, Theorem B.2(b)).
- Prove that if $\mathcal L$ is locally Lipschitz and admits a chain rule and $\theta$ is a gradient flow arc with $\frac{d\theta}{dt}\in-\partial^\circ \mathcal L(\theta(t))$, then $\frac{d}{dt}\mathcal L(\theta(t))=-\|\frac{d\theta}{dt}\|_2^2$ for almost every $t>0$ (used without proof in Lyu and Li, 2020, arXiv:1906.05890v4, Lemma I.3, citing Davis, Drusvyatskiy, Kakade and Lee, 2020, Lemma 5.2).
- Prove that $\frac12\frac{d\rho^2}{dt}=L\nu(t)$ for almost every $t\ge0$, where $\nu(t)=\sum_{n=1}^Ne^{-f(q_n)}f'(q_n)q_n$ (Lyu and Li, 2020, arXiv:1906.05890v4, Theorem B.4).
- Prove that $f(q_{\min})-\log N\le\log\frac1{\mathcal L}\le f(q_{\min})$ (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, Lemma A.5(a)).
- Prove that $\nu(t)\ge\frac{g(\log\frac1{\mathcal L})}{g'(\log\frac1{\mathcal L})}\mathcal L$ for all $t>t_0$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma B.5).
- Prove that $\frac{d}{dt}\log\rho>0$ for almost every $t>t_0$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma B.1).
- Prove that $\frac{d}{dt}\log\tilde\gamma\ge L\bigl(\frac{d}{dt}\log\rho\bigr)^{-1}\bigl\|\frac{d\hat\theta}{dt}\bigr\|_2^2$ for almost every $t>t_0$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma B.1).
- Prove that for all $t>t_0$, $G(1/\mathcal L(t))\ge L^2\tilde\gamma(t_0)^{2/L}(t-t_0)$, where $G(x)=\int_{1/\mathcal L(t_0)}^x\frac{g'(\log u)^2}{g(\log u)^{2-2/L}}\,du$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma B.6).
- Define a KKT point of (P) $\min\frac12\|\theta\|_2^2$ subject to $q_n(\theta)\ge1$ for $n\in[N]$: a feasible $\theta$ with $\lambda_1,\dots,\lambda_N\ge0$ and $h_n\in\partial^\circ q_n(\theta)$ such that $\theta=\sum_n\lambda_nh_n$ and $\lambda_n(q_n(\theta)-1)=0$ for all $n$; an $(\epsilon,\delta)$-KKT point, where instead $\|\theta-\sum_n\lambda_nh_n\|_2\le\epsilon$ and $\lambda_n(q_n(\theta)-1)\le\delta$; and MFCQ at a feasible $\theta$: some $v$ has $\langle v,h\rangle>0$ for every $h\in\partial^\circ q_n(\theta)$ and every $n$ with $q_n(\theta)=1$ (Lyu and Li, 2020, arXiv:1906.05890v4, Definitions C.2, C.5 and C.6).
- Prove that (P) satisfies MFCQ at every feasible point (stated without proof in Lyu and Li, 2020, arXiv:1906.05890v4, Lemma C.7).
- Prove that if $x_k$ are $(\epsilon_k,\delta_k)$-KKT points of (P) with $\epsilon_k\to0$, $\delta_k\to0$ and $x_k\to x$, and MFCQ holds at $x$, then $x$ is a KKT point of (P) (used without proof in Lyu and Li, 2020, arXiv:1906.05890v4, Theorem C.4, citing Dutta, Deb, Tulshyan and Arora, 2013, Theorem 3.6).
- Define $\beta(t)=\langle\hat\theta,\frac{d\theta}{dt}\rangle/\|\frac{d\theta}{dt}\|_2$ and $B_1=\sup\{\|h\|_2:\theta\in S^{d-1},h\in\partial^\circ q_n(\theta),n\in[N]\}$ (Lyu and Li, 2020, arXiv:1906.05890v4, Section C.3).
- Prove that, with $C_1=\sqrt2/\tilde\gamma(t_0)^{1/L}$ and $C_2=\frac{2eNK^2}{L\tilde\gamma(t_0)^{2/L}}\bigl(\frac{B_1}{\tilde\gamma(t_0)}\bigr)^{\log_2K}$, if $\log\frac1{\mathcal L}\ge b_g$ at a time $t>t_0$, then $\theta/q_{\min}(\theta)^{1/L}$ is an $(\epsilon,\delta)$-KKT point of (P) with $\epsilon=C_1\sqrt{1-\beta}$ and $\delta=C_2/\log\frac1{\mathcal L}$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma C.8).
- Prove that for all $t_2>t_1\ge t_0$, $\int_{t_1}^{t_2}(\beta(\tau)^{-2}-1)\frac{d}{d\tau}\log\rho(\tau)\,d\tau\le\frac1L\log\frac{\tilde\gamma(t_2)}{\tilde\gamma(t_1)}$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma C.9).
- Prove that for all $t_2>t_1\ge t_0$ there is $t_*\in(t_1,t_2)$ with $\beta(t_*)^{-2}-1\le\frac1L\cdot\frac{\log\tilde\gamma(t_2)-\log\tilde\gamma(t_1)}{\log\rho(t_2)-\log\rho(t_1)}$ (Lyu and Li, 2020, arXiv:1906.05890v4, Corollary C.10).
- Prove that $\|\frac{d\hat\theta}{dt}\|_2\le\frac{B_1}{L\tilde\gamma}\cdot\frac{d}{dt}\log\rho$ for almost every $t>t_0$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma C.11).
- Prove that for every limit point $\bar\theta$ of $\{\hat\theta(t):t\ge0\}$ there is a sequence $t_m\uparrow+\infty$ with $\hat\theta(t_m)\to\bar\theta$ and $\beta(t_m)\to1$ (Lyu and Li, 2020, arXiv:1906.05890v4, Lemma C.12).

## Sources

- K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*, Eighth International Conference on Learning Representations (ICLR 2020), Theorems 4.1 and 4.4. <https://openreview.net/forum?id=SJeLIgBKPS>
- arXiv:1906.05890v4 (2020), read; published as K. Lyu and J. Li, *Eighth International Conference on Learning Representations* (ICLR 2020).
