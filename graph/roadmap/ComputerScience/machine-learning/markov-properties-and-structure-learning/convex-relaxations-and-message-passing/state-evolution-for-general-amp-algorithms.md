# Javanmard-Montanari: state evolution for general approximate message passing algorithms

For approximate message passing with Onsager correction, symmetric Gaussian matrices and block-dependent Lipschitz denoisers acting on vector-valued iterates, the block empirical laws of the iterates follow a deterministic Gaussian state evolution.

**Theorem (Javanmard–Montanari).** Fix $q\ge1$. For each $N$ let $A=G+G^\top\in\mathbb R^{N\times N}$ with $G_{ij}$ i.i.d. $N(0,(2N)^{-1})$, let $[N]=C^N_1\cup\dots\cup C^N_q$ be a partition with $|C^N_a|/N\to c_a\in(0,1]$ (so $c_a=1$ only when $q=1$), let $y_i\in\mathbb R^q$ be deterministic side information whose empirical law over $C^N_a$ converges weakly to a probability measure $P_a$, and let $g:\mathbb R^q\times\mathbb R^q\times[q]\times\mathbb N\to\mathbb R^q$ be such that $(x,y)\mapsto g(x,y,a,t)$ is Lipschitz jointly in its two vector arguments for each $a,t$, and $x\mapsto g(x,y,a,t)$ is continuously differentiable (this smooth specialization makes the Jacobians in the Onsager term defined at every iterate). Set $f^i(x,t)=g(x,y_i,a,t)$ for $i\in C^N_a$ and, with a deterministic initial condition $x^0\in(\mathbb R^q)^N$, define for $t\ge0$

$$
x^{t+1}=A\,f(x^t;t)-\mathsf B_t\,f(x^{t-1};t-1),\qquad (\mathsf B_tv)_i=\Big(\frac1N\sum_{j=1}^{N}\frac{\partial f^j}{\partial x}(x^t_j,t)\Big)v_i,
$$

with $f(x^{-1};-1)=0$. Assume that $\frac1{|C^N_a|}\sum_{i\in C^N_a}g(x^0_i,y_i,a,0)g(x^0_i,y_i,a,0)^\top\to\hat\Sigma^0_a$ as $N\to\infty$ (a deterministic limit of deterministic quantities), with $\hat\Sigma^0_a$ positive definite, and that for some $k\ge2$ the moments $\mathbb E_{P_a}\|Y_a\|^{2k-2}$ are finite and are the limits of the corresponding empirical moments. Define the state evolution $\Sigma^t=\sum_{b=1}^{q}c_b\hat\Sigma^{t-1}_b$ and $\hat\Sigma^t_a=\mathbb E\big[g(Z^t,Y_a,a,t)g(Z^t,Y_a,a,t)^\top\big]$ with $Z^t\sim N(0,\Sigma^t)$ independent of $Y_a\sim P_a$. Then for every $t\ge1$, every $a\in[q]$ and every pseudo-Lipschitz $\psi:\mathbb R^q\times\mathbb R^q\to\mathbb R$ of order $k$, almost surely

$$
\lim_{N\to\infty}\frac{1}{|C^N_a|}\sum_{j\in C^N_a}\psi(x^t_j,y_j)=\mathbb E\,\psi(Z^t,Y_a).
$$

## Expansion

The proof follows Bolthausen's conditioning technique: conditionally on the past iterates, $A$ has the law of its conditional mean, which the past determines, plus an independent copy of $A$ projected on both sides orthogonally to the span of earlier directions. The Onsager term cancels the bias that the conditional mean contributes, giving Gaussian limits for each block. Rectangular and spatially coupled matrices are reduced to this symmetric vector-valued form in the source. A good expansion adds pages for pseudo-Lipschitz functions, converging sequences of AMP instances, the conditioning lemma and the state-evolution recursion.

## Depends on

- [Joint state evolution for symmetric AMP](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/symmetric-amp-joint-state-evolution.md)
- [Approximate Message Passing (AMP) and the Onsager reaction term](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/approximate-message-passing-and-onsager-term.md)
- [Bolthausen's iterative Gaussian conditioning lemma](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/bolthausen-iterative-gaussian-conditioning.md)

## Proof depends on

- [Joint state evolution for symmetric AMP](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/symmetric-amp-joint-state-evolution.md)
- [Approximate Message Passing (AMP) and the Onsager reaction term](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/approximate-message-passing-and-onsager-term.md)
- [Bolthausen's iterative Gaussian conditioning lemma](../../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/bolthausen-iterative-gaussian-conditioning.md)

## Sources

- A. Javanmard, A. Montanari, *State evolution for general approximate message passing algorithms, with applications to spatial coupling*, Information and Inference 2(2):115-144, 2013 (numbering as in arXiv:1211.5164v2). Definitions 1-3, equations (5)-(9) and Theorem 1. <https://doi.org/10.1093/imaiai/iat004>
