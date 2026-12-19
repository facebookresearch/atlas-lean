# Hara-Slade Mean-Field Behavior of Self-Avoiding Walks in d >= 5

For nearest-neighbour self-avoiding walk on $\mathbb{Z}^d$ with $d\ge 5$, the walk count satisfies $c_n\sim A\mu^n$ and the mean-square end-to-end distance is asymptotic to $Dn$, so $\gamma=1$ and $\nu=1/2$; moreover the diffusively rescaled walk converges in distribution to Brownian motion.

Let $d\ge 5$, let $c_n$ be the number of $n$-step nearest-neighbour self-avoiding walks on $\mathbb{Z}^d$ starting at the origin, let $\mu$ be the connective constant, and let $\langle\cdot\rangle_n$ denote expectation under the uniform distribution on these $c_n$ walks. Then there are constants $A,D\in(0,\infty)$ such that:

1. $\displaystyle\lim_{n\to\infty}\frac{c_n}{\mu^n}=A$.

2. $\displaystyle\lim_{n\to\infty}\frac{\langle|\omega(n)|^2\rangle_n}{n}=D$, where $|\cdot|$ is the Euclidean norm.

3. Let $X_n\in C([0,1],\mathbb{R}^d)$ be the linear interpolation of $t\mapsto\omega(\lfloor nt\rfloor)/\sqrt{Dn}$ at the points $t=j/n$, with $\omega$ uniform among $n$-step self-avoiding walks. Then $X_n$ converges in distribution to a Brownian motion $W$ with $W(0)=0$ and covariance

$$
\mathbb{E}\big[W(s)W(t)^{\mathsf T}\big]=\frac{\min(s,t)}{d}\,I_d\qquad(s,t\in[0,1]).
$$

Hara and Slade obtain items 1 and 2 with error terms of order $n^{-\epsilon}$ for some $\epsilon>0$.

## Context

This theorem rigorously establishes that excluded volume is irrelevant for polymers above the upper critical dimension four, as predicted by renormalization-group arguments, with mean-field (random-walk) exponents. It is the flagship application of the lace expansion.

## Depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Proof depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Expansion

The proof rewrites the generating function $\sum_n c_n z^n$ and its two-point version through the lace expansion, which expresses self-avoiding walk as simple random walk with a convolution correction $\Pi_z$. A bootstrap argument with the infrared bound shows that the diagrammatic bounds on $\Pi_z$ are small uniformly up to the critical point $z_c=1/\mu$ when $d\ge 5$ (with a computer-assisted verification of numerical bounds in low dimensions), and then a fractional-derivative analysis near $z_c$ gives the asymptotics of $c_n$ and of the mean-square displacement. Brownian convergence follows from convergence of finite-dimensional distributions via the lace expansion with Fourier variables, plus tightness. Prerequisites: the lace expansion identity, diagrammatic estimates for simple random walk in $d\ge 5$, the bootstrap lemma, and Tauberian-type transfer from generating functions to coefficients.

## Sources

- T. Hara and G. Slade, Self-avoiding walk in five or more dimensions I. The critical behaviour, Commun. Math. Phys. 147 (1992) 101-136, [doi:10.1007/BF02099530](https://doi.org/10.1007/BF02099530)
