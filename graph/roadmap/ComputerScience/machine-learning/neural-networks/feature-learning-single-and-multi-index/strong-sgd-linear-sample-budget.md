# Strong SGD learnability with a linear sample budget

Fix an integer $P\ge 1$ and $h:\{-1,1\}^P\to\mathbb R$. For an ambient dimension $d\ge P$ and an unknown set $I\subseteq[d]=\{1,\ldots,d\}$ of size $P$, the target is $f_*(x)=h(x_I)$. Write $x_I$ for the selected coordinates. Draw $x$ uniformly on $\{-1,1\}^d$ and set $y=f_*(x)+\nu$ with bounded, independent, mean-zero noise $\nu$. The test error of a predictor $F$ is $\mathbb E_x[(F(x)-f_*(x))^2]$.

At step $k$, the $N$ neurons have parameters $\theta_j^k=(a_j^k,w_j^k)\in\mathbb R\times\mathbb R^d$. For activation $\sigma:\mathbb R\to\mathbb R$, put

$$
\phi((a,w),x)=a\sigma(\langle w,x\rangle),\qquad
F_k(x)=\frac1N\sum_{j=1}^N\phi(\theta_j^k,x).
$$

One-pass batch stochastic gradient descent (SGD) uses $n$ samples in total, with a fresh batch of $b$ pairs $(x_{ki},y_{ki})$ at each step $k$ starting at $k=0$. With nonnegative layer step sizes $\eta_k^a,\eta_k^w$ and penalties $\lambda_a,\lambda_w\ge0$, let $H_k=\operatorname{diag}(\eta_k^a,\eta_k^w I_d)$ and $\Lambda=\operatorname{diag}(\lambda_a,\lambda_w I_d)$, where $I_d$ is the identity matrix. Update all neurons by

$$
\theta_j^{k+1}=\theta_j^k+H_k\left(
\frac1b\sum_{i=1}^b(y_{ki}-F_k(x_{ki}))\nabla_\theta\phi(\theta_j^k,x_{ki})-\Lambda\theta_j^k\right).
$$

The common assumptions A0 to A2 use a bound $K$ independent of $d$:

- The activation has three derivatives and $\sup_x|\sigma^{(r)}(x)|\le K$ for $r=0,1,2,3$, with $\sigma^{(0)}=\sigma$.
- All sample pairs are independent and identically distributed, with $|y|\le K$.
- The initial neurons are independent draws with $(a_j^0,\sqrt d\,w_j^0)$ of law $\mu_a\otimes\mu_w^{\otimes d}$. These two real laws do not depend on $d$. The first is supported on $[-K,K]$ and the second is symmetric about zero and $K^2$-sub-Gaussian.

In either regime below, **strong $O(d)$-SGD-learnability** of $h$ means that for each $\varepsilon>0$ there are positive $C,T$ depending on $h,\varepsilon$ such that for all integers

$$
d\ge C,\qquad n\ge Cd,\qquad C\le N\le e^d,
$$

one can choose the activation, initial laws, positive integer batch size, penalties and step sizes satisfying A0 to A2 and the regime's conditions, with $\lambda_a,\lambda_w\le K$. The same choices must work for every $I$: after $k_0=n/b$ steps the test error is at most $\varepsilon$ with probability at least $9/10$ over initialization and samples.

- **Continuous regime (A3):** $b\le d$ and there is a scale $\eta>0$ with $k_0\le T/\eta$. For each layer $\ell\in\{a,w\}$, the steps are at most $K\eta$ and successive steps differ in absolute value by at most $K\eta^2$.
- **Discrete regime (D3):** $k_0\le T$ and each layer's steps are at most $K$.

## Depends on

- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)
- [Mean-field representation of two-layer neural networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-two-layer-network-representation.md)
- [Sub-Gaussian moment-generating function](../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Section 2, (2-NN), (bSGD), A0 to A3 and Definition 4, and Appendix C, D3 and Definition 22. <https://proceedings.mlr.press/v178/abbe22a.html>
