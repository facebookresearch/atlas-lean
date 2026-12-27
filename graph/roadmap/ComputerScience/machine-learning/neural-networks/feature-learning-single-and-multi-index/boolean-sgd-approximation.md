# Dimension-free approximation of one-pass batch SGD

Consider a real target $h(x_I)$ on uniform sign vectors $x\in\{-1,1\}^d$, where $I\subseteq\{1,\ldots,d\}$ has size $P\ge1$. Use the one-pass batch SGD update with width $N$, batch size $b$ and assumptions A0 to A2 with bound $K$. For each layer $\ell\in\{a,w\}$ take $0\le\lambda_\ell\le K$ and a schedule $\xi^\ell:[0,\infty)\to[0,\infty)$ bounded by $K$ with Lipschitz constant at most $K$. At step $k$ use $\eta_k^\ell=\eta\xi^\ell(k\eta)$ for a time increment $\eta>0$.

Write $F_k$ for the finite network after $k$ updates and $F_{\rho_t}$ for the prediction of the continuous dimension-free dynamics with the same target, activation, initial laws, penalties and schedules. There are constants $K_0,K_1$ depending only on the assumption bounds, not on $d,P$ or the horizon $T$, with the following property. For $T\ge1$ and

$$
1\le b\le d,\qquad 1\le N\le e^d,\qquad
0<\eta\le e^{-K_0T^3}\frac{b}{d+\log N},
$$

with probability at least $1-1/N$ over initialization and batches, the following holds simultaneously for all integer steps $1\le k\le T/\eta$:

$$
\left(\mathbb E_x\left[\big(F_k(x)-F_{\rho_{k\eta}}(x_I)\big)^2\right]\right)^{1/2}
\le e^{K_1T^7}\left(
\sqrt{\frac{P+\log d}{d}}+\sqrt{\frac{\log N}{N}}
+\sqrt{\frac{d+\log N}{b}}\sqrt{\eta}\right).
$$

The expectation is over a fresh uniform input.

## Depends on

- [Strong SGD learnability with a linear sample budget](strong-sgd-linear-sample-budget.md)
- [Continuous dimension-free dynamics for sparse Boolean targets](boolean-dimension-free-dynamics.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Stein's lemma](../../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Section 2, (bSGD) and A0 to A2, Section 3, A3′ and Theorem 5, and Appendices B.2.1 and B.4 (Theorem 16). <https://proceedings.mlr.press/v178/abbe22a.html>
