# Stationary phase asymptotic expansion

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open, let $\varphi \in C^\infty(U; \mathbb{R})$ have a unique nondegenerate critical point $x_0 \in U$ on $K = \operatorname{supp}(u)$ ($u \in C_c^\infty(U; \mathbb{C})$), and set $H = \operatorname{Hess} \varphi(x_0)$ ($\det H \neq 0$). Then $\int_U e^{i\lambda\varphi} u\,dx$ admits a full asymptotic expansion as $\lambda \to +\infty$.

Write $\operatorname{sgn}(H) = n_+ - n_-$ for the signature of the real symmetric invertible matrix $H$ (the number of positive eigenvalues minus the number of negative eigenvalues). There exists a sequence of differential operators $(L_j)_{j \ge 0}$ (independent of $k$), each of order at most $2j$ with $L_0 = 1$ and coefficients rational in $H^{-1}$ and polynomial in derivatives of $\varphi$ at $x_0$ of order at most $2j + 2$, such that for every integer $k \ge 1$ and all $\lambda \ge 1$,

$$
\int_U e^{i \lambda \varphi(x)} u(x)\,dx = \left(\frac{2\pi}{\lambda}\right)^{n/2} |\det H|^{-1/2} e^{i \lambda \varphi(x_0) + i \frac{\pi}{4} \operatorname{sgn}(H)} \sum_{j=0}^{k-1} \lambda^{-j} (L_j u)(x_0) + R_k(\lambda),
$$

where the remainder satisfies

$$
|R_k(\lambda)| \le C_k \lambda^{-n/2 - k} \sum_{|\alpha| \le 2k + n + 1} \sup_{x \in K} |\partial^\alpha u(x)|
$$

for a constant $C_k$ depending on $n$, $k$, $K$, and $\varphi$ (uniformly on compact families of phases with $\det H$ bounded away from $0$; in Hörmander Theorem 7.7.5, the corresponding bound with $2k$ derivatives carries the factor $\lambda^{-k}$). In particular, the leading term as $\lambda \to +\infty$ is the $j = 0$ summand above with $L_0 = 1$.

## Depends on

- [Non-stationary phase estimate](non-stationary-phase-estimate.md)

## Proof depends on

- [Non-stationary phase estimate](non-stationary-phase-estimate.md)
- [The Gaussian is a Schwartz function](../schwartz-space/gaussian-mem-schwartz.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorems 7.7.5 and 7.7.6, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Chapter 3 (Section 3.5), [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
