# Truncated terminal gains give the same utility value

In the [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md), let $W \in L^{\hat u}_+$ with $W \ne 0$ and $x \in \mathbb R$. If $g \in L^{\hat u}_+$ and $k \in \mathcal K^W$, then $k \wedge g \in \mathcal C^W$, and

$$\sup_{k \in \mathcal K^W} E[u(x + k)] = \sup_{f \in \mathcal C^W} E[u(x + f)].$$

## Depends on

- [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md)

## Proof

If $k \in \mathcal K^W$, then $k^- \le cW$ for some $c > 0$, so $k^- \in L^{\hat u}_+$ because $L^{\hat u}$ is a lattice containing $W$. Since $L^{\hat u}$ is a Banach lattice, $k^+ \wedge g \in L^{\hat u}_+$, and hence $k \wedge g = k^+ \wedge g - k^- \in L^{\hat u}$; moreover $k \wedge g = k - (k - k \wedge g) \in \mathcal K^W - L^0_+$. So $k \wedge g \in \mathcal C^W$.

Since $u$ is increasing,

$$\sup_{k \in \mathcal K^W} E[u(x + k)] = \sup_{h \in \mathcal K^W - L^0_+} E[u(x + h)] \ge \sup_{f \in \mathcal C^W} E[u(x + f)].$$

For the reverse inequality, let $k \in \mathcal K^W$ with $E[u(x + k)] > -\infty$. Then $E[u(-(x + k)^-)] > -\infty$, and for large $n$ the constant $n$ lies in $L^{\hat u}_+$ and $(x + k \wedge n)^- = (x + k)^-$, so $E[u(x + k \wedge n)] > -\infty$. As $n \uparrow \infty$, $u(x + k \wedge n) \uparrow u(x + k)$ and these variables are bounded below by the integrable $u(x + k \wedge n_0)$ for a fixed large $n_0$, so monotone convergence gives $E[u(x + k \wedge n)] \uparrow E[u(x + k)]$; each $k \wedge n$ lies in $\mathcal C^W$. If $E[u(x + k)] = -\infty$ for every $k \in \mathcal K^W$, both sides equal $-\infty$.

## Sources

- S. Biagini and M. Frittelli, "A unified framework for utility maximization problems: an Orlicz space approach", *The Annals of Applied Probability* 18(3):929–966, 2008, <https://doi.org/10.1214/07-AAP469>, read from the IMS electronic reprint arXiv:0806.2582v1, which differs from the original only in pagination and typographic detail: Section 3, Lemma 15 and its proof, here stated for the space $L^{\hat u}$.
