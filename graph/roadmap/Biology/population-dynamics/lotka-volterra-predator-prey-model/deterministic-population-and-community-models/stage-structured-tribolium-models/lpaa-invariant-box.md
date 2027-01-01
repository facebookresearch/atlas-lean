# An invariant box for the LPAA map

Let $F$ be the [LPAA map](README.md) on states $(L,P,A_1,A_2)\in\mathbb R^4$. Assume $b\ge 0$, $\mu_l,\mu_p\le 1$, $0<\mu_a\le 1$, $c_1>0$ and $c_2\ge 0$. Put

$$\hat L=\frac{b}{ec_1},\qquad \hat P=(1-\mu_l)\hat L,\qquad \hat A_1=(1-\mu_p)\hat P.$$

For each $K\ge 0$, the box

$$\Omega_K=\left\{(L,P,A_1,A_2)\in\mathbb R_{\ge 0}^4:\ L\le\hat L,\ P\le\hat P,\ A_1\le\hat A_1,\ A_2\le\frac{\hat A_1}{\mu_a}+K\right\}$$

is positively invariant: $F(\Omega_K)\subseteq\Omega_K$. In particular, taking $K=A_2(0)$, the initial nonnegative abundance of mature adults, gives the invariant region $\Omega$ of the flour beetle model.

## Sources

- Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy and Yang Kuang, *Dynamics of an LPAA Model for Tribolium Growth: Insights into Population Chaos*, SIAM Journal on Applied Mathematics 84 (2024), 2300–2320; arXiv:2411.14603, Lemma 4.1 ($K=A_2(0)$).
