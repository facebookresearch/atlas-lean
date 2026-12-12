# Picard estimates uniform in the initial value and parameters

Let $U\subseteq\mathbb C\times\mathbb C\times\mathbb C^p$ be open, let $f:U\to\mathbb C$ be complex differentiable as a function of $(z,w,\lambda)$, and let $(a,b,\lambda_0)\in U$. Let $r,s,\tau>0$ be such that the closed polydisc

$$
N=\{(z,w,\lambda): |z-a|\le r,\ |w-b|\le s,\ |\lambda-\lambda_0|\le\tau\}
$$

lies in $U$, and let $M,L\ge0$ satisfy $|f|\le M$ on $N$ and $|f(z,w_1,\lambda)-f(z,w_2,\lambda)|\le L|w_1-w_2|$ for $(z,w_1,\lambda),(z,w_2,\lambda)\in N$. Let $\rho>0$ satisfy $\rho\le r$ and $2M\rho\le s$. Then for every $v$ with $|v-b|\le s/2$ and every $\lambda$ with $|\lambda-\lambda_0|\le\tau$, the Picard iterates $v_m(\cdot\,;v,\lambda)$ of

$$
w'=f(z,w,\lambda),\qquad w(a)=v,
$$

started at the constant $v$, are defined and holomorphic on $D_\rho=\{|z-a|<\rho\}$, take values in the closed disc $|w-v|\le s/2$, and satisfy, for every $m\ge0$ and $z\in D_\rho$,

$$
|v_{m+1}(z;v,\lambda)-v_m(z;v,\lambda)|\le\frac{(L\,|z-a|)^m}{m!}\,M\rho .
$$

Hence the iterates converge uniformly on $D_\rho\times\{|v-b|\le s/2\}\times\{|\lambda-\lambda_0|\le\tau\}$.

## Depends on

- [Complex Picard operator](complex-picard-operator.md)

## Proof depends on

- [The complex Picard operator keeps analyticity and the target disc](picard-operator-keeps-analyticity-and-the-target-disc.md)
- [Factorial estimate for complex Picard iterates](factorial-estimate-for-complex-picard-iterates.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, proof of Theorem 4.2, p. 113 (the constants in the convergence estimates can be taken uniform on a small compact neighborhood of the initial data and parameters), and §2.4, proof of Theorem 2.9, p. 44 (the choice of half the radius around nearby initial data).
