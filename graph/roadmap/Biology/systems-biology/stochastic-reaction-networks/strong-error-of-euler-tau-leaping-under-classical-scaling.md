# Strong error of Euler tau-leaping under the classical scaling

Anderson, Ganguly and Kurtz (2011, Section 2) consider a reaction network with $d$ species and reactions $k = 1, \dots, K$ with source vectors $\nu^s_k$ and reaction vectors $\nu_k$, in the classical scaling: for a system size $V \ge 1$ the initial abundances scale with $V$ and the mass-action rate constants are $c^V_k = d_k/V^{\nu^s_k\cdot\mathbf 1 - 1}$ with $d_k > 0$. Let $x(t)$ be the solution of the deterministic mass-action equation (2.1) with rate constants $d_k$, and let $\gamma \ge 0$ be a $C^\infty$ function with compact support in $\mathbb R^d_{>0}$ with $\gamma(x) = 1$ for all $x \in B_r(x(t))$ and all $t \in [0, T]$, for some $r > 0$, where $T > 0$ is the time horizon of the bound below. The intensities are the truncated mass-action intensities

$$\lambda^V_k(x) = \gamma(x/V)\,c^V_k\prod_{\ell=1}^d\frac{x_\ell!}{(x_\ell - \nu^s_{k\ell})!}$$

(their (2.6)), and $A^V_k(x) = V^{-1}\lambda^V_k(Vx)$; for each $k$ and each multi-index $\alpha$ there is $L_{k,\alpha} > 0$, independent of $V \ge 1$, with $\sup_{x \in \mathbb R^d}|D^\alpha A^V_k(x)| \le L_{k,\alpha}$ (their (2.7), which writes a single constant $L_k$ for all $|\alpha| < \infty$; a uniform bound over all orders would force the compactly supported $C^\infty$ function $A^V_k$ to be real analytic and hence zero, and the proof of Theorem 3.2 uses only $|\alpha| \le 1$). The normalized process $X^V$ satisfies the random time-change representation

$$X^V(t) = X^V(0) + \sum_{k=1}^K \frac{\nu_k}{V}\, Y_k\Bigl(V\int_0^t A^V_k(X^V(s))\,ds\Bigr)$$

with independent unit-rate Poisson processes $Y_k$ (their (3.1)). For $0 < \beta < 1$ let $h_V = V^{-\beta}$ (their (2.5)), let $\eta(s) = h_V\lfloor s/h_V \rfloor$, and let the Euler tau-leap process $Z^V$ be defined by the same equation with $A^V_k(Z^V(\eta(s)))$ in place of $A^V_k(X^V(s))$, driven by the same $Y_k$ and started at $Z^V(0) = X^V(0)$ (their (3.2)). Then for every $T > 0$ there is $C = C(T)$, independent of $V$, with

$$\sup_{t \le T} E\,|X^V(t) - Z^V(t)| \le C\, V^{-\beta} = C\, h_V$$

(their Theorem 3.2).

## Depends on

- [Common-Poisson model for Euler tau-leaping](common-poisson-model-for-euler-tau-leaping.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md)
- [Jump rates of a Poisson time change](../../../Probability/markov-chains/density-dependent-markov-chains/jump-rates-of-a-poisson-time-change.md)

## Proof depends on

- [Integrated reaction intensity is a clock stopping time](integrated-reaction-intensity-is-a-clock-stopping-time.md)
- [Common-Poisson clock count-difference identity](common-poisson-clock-count-difference-identity.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

1. Prove that $E\left|Y_k\left(V\int_0^tA_k^V(X^V(s)) ds\right)-Y_k\left(V\int_0^tA_k^V(Z^V(\eta(s))) ds\right)\right|=V E\left|\int_0^t\bigl(A_k^V(X^V(s))-A_k^V(Z^V(\eta(s)))\bigr) ds\right|$ (§3.1, Lemma 3.1 as applied in the proof of Theorem 3.2).
2. Prove that there is $C$ independent of $V$ with $\sup_{s\le T}E\left|Z^V(s)-Z^V(\eta(s))\right|\le C h_V$ (§3, proof of Theorem 3.2).
3. Separate target: the limit of $V^\beta(X^V - Z^V)$, the exact first-order asymptotics of the error (Theorem 3.10), with its hypotheses.
4. The weak-error expansion (Theorem 4.1), and the comparison with the midpoint method, as separate statements.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, Error analysis of tau-leap simulation methods, Ann. Appl. Probab. 21 (2011), 2226–2262, Section 2 (equations (2.1), (2.5)–(2.7)), equations (3.1)–(3.2), Theorems 3.2, 3.10, 4.1. <https://doi.org/10.1214/10-aap756>
