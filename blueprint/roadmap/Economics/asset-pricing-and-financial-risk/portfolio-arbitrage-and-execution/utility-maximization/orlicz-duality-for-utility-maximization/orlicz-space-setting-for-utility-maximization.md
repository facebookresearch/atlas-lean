# Orlicz space setting for utility maximization

Let $S$ be an $\mathbb R^d$-valued semimartingale on $(\Omega, \mathcal F, (\mathcal F_t)_{t \le T}, P)$ under the usual conditions, and let $u : \mathbb R \to \mathbb R \cup \{-\infty\}$ be increasing and concave on the interior $(a, \infty)$ of its effective domain, with $a \in [-\infty, 0)$, $u = -\infty$ on $(-\infty, a)$ when $a$ is finite, and $\lim_{x \to -\infty} u(x) = -\infty$. Let $\Phi(y) = \sup_{x \in \mathbb R}(u(x) - xy)$ for $y \ge 0$.

- The *Young function* of $u$ is $\hat u(x) = -u(-|x|) + u(0)$, and

    $$L^{\hat u} = \{f \in L^0 : E[\hat u(\alpha f)] < \infty \text{ for some } \alpha > 0\}$$

    is its Orlicz space, a Banach lattice under the Luxemburg norm $N_{\hat u}(f) = \inf\{c > 0 : E[\hat u(f/c)] \le 1\}$. If $a$ is finite, $L^{\hat u} = L^\infty$.

- Every $z$ in the norm dual $(L^{\hat u})^*$ decomposes uniquely as $z = z_r + z_s$ with $z_r$ order continuous (*regular*) and $z_s$ lattice orthogonal to all order-continuous functionals (*singular*). A nonnegative regular functional acts as $z_r(f) = E[f\,dz_r/dP]$ for a density $dz_r/dP \ge 0$, and $\|z_s\|$ is the dual norm.
- For $W \in L^0_+$, the *$W$-admissible strategies* are

    $$\mathcal H^W = \{H \in L(S) : (H \cdot S)_t \ge -cW \text{ for all } t \le T, \text{ for some } c > 0\}$$

    $\mathcal K^W = \{(H \cdot S)_T : H \in \mathcal H^W\}$ and $U^W(x) = \sup_{k \in \mathcal K^W} E[u(x + k)]$.

- $W$ is *suitable* if $W \ge 1$ and for each $i$ there is $H^i \in L(S^i)$, almost surely never zero, with $|(H^i \cdot S^i)_t| \le W$ for all $t \le T$ almost surely. $W$ is *compatible* if $E[u(-\alpha W)] > -\infty$ for all $\alpha > 0$, and *weakly compatible* if this holds for some $\alpha > 0$, equivalently $W \in L^{\hat u}$.
- $\mathcal C^W = (\mathcal K^W - L^0_+) \cap L^{\hat u}$, $(\mathcal C^W)^0$ is its polar in $(L^{\hat u})^*$, and $\mathcal M^W = \{Q \in (\mathcal C^W)^0 : Q(1_\Omega) = 1\}$.
- *Assumption (A1)*: $u$ is strictly concave and continuously differentiable on $(a, \infty)$ with $u'(a+) = \infty$ and $u'(\infty) = 0$. *Assumption (A2)*: for one, equivalently every, $\lambda > 0$, the measures $Q \ll P$ with $E[\Phi(dQ/dP)] < \infty$ are those with $E[\Phi(\lambda\,dQ/dP)] < \infty$.
- $\mathcal N^W$ is the set of $Q \in \mathcal M^W$ with $Q_r \ne 0$ and $E[\Phi(dQ_r/dP)] < \infty$; $\mathcal K^W_\Phi(x)$ is the set of $f \in L^0$ with $f \in L^1(Q_r)$ and $E_{Q_r}[f] \le x + \|Q_s\|$ for all $Q \in \mathcal N^W$, and $U^W_\Phi(x) = \sup_{f \in \mathcal K^W_\Phi(x)} E[u(f)]$.

## Sources

- S. Biagini and M. Frittelli, "A unified framework for utility maximization problems: an Orlicz space approach", *The Annals of Applied Probability* 18(3):929–966, 2008, <https://doi.org/10.1214/07-AAP469>, read from the IMS electronic reprint arXiv:0806.2582v1, which differs from the original only in pagination and typographic detail: Sections 1–2, (3)–(8), Definitions 2, 3 and 5, Section 2.1.1, Section 2.2; Section 3, Definition 12, $\mathcal C^W$ and (17); Section 4, Remark 24 and (33). Weak compatibility is stated here in the form $E[u(-\alpha W)] > -\infty$ for some $\alpha > 0$, the convention consistent with Example 4 and with $W \in L^{\hat u}$ (Section 1).
