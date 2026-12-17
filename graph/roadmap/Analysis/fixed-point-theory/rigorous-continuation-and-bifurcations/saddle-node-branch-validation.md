# Validation of solution branches through a saddle-node bifurcation

Near a fold, a branch of $F(\lambda, u) = 0$ is not a graph over $\lambda$, but it is a graph over the coordinate $\alpha$ along an approximate kernel vector $v^*$. Applying the [constructive implicit function theorem](constructive-implicit-function-theorem.md) in the coordinates $u = u^* + \alpha v^* + Hw$, with $\alpha$ as parameter and $(\lambda, w)$ as unknowns, encloses a unique smooth branch $\alpha \mapsto (\lambda(\alpha), u(\alpha))$ in an explicit window around an approximate fold point, using only a residual bound, a kernel residual and a bound on an inverse.

**Setting.** Let $\mathcal{U}$ and $\mathcal{V}$ be Banach spaces and let $F : \mathbb{R} \times \mathcal{U} \to \mathcal{V}$ be [Fréchet differentiable](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md). Fix $(\lambda^*, u^*) \in \mathbb{R} \times \mathcal{U}$ and assume the local Lipschitz bounds

**(A)** there are constants $M_1, M_2, M_3, M_4 \ge 0$ and $d_u, d_\lambda > 0$ such that for all $(\lambda, u)$ with $\|u - u^*\|_{\mathcal{U}} \le d_u$ and $|\lambda - \lambda^*| \le d_\lambda$,

$$
\|D_u F(\lambda, u) - D_u F(\lambda^*, u^*)\|_{L(\mathcal{U}, \mathcal{V})} \le M_1 \|u - u^*\|_{\mathcal{U}} + M_2 |\lambda - \lambda^*|, \qquad \|D_\lambda F(\lambda, u) - D_\lambda F(\lambda^*, u^*)\|_{\mathcal{V}} \le M_3 \|u - u^*\|_{\mathcal{U}} + M_4 |\lambda - \lambda^*| .
$$

Let $v^* \in \mathcal{U} \setminus \{0\}$ and constants $\rho, \sigma \ge 0$ satisfy

$$
\|F(\lambda^*, u^*)\|_{\mathcal{V}} \le \rho, \qquad \|D_u F(\lambda^*, u^*)[v^*]\|_{\mathcal{V}} \le \sigma .
$$

Let $\mathcal{W}$ be a Banach space and $H : \mathcal{W} \to \mathcal{U}$ an injective bounded linear operator with closed range such that $\mathcal{U} = \operatorname{span}[v^*] \oplus R(H)$. Consider the bordered operator

$$
\mathcal{B} : \mathbb{R} \times \mathcal{W} \to \mathcal{V}, \qquad \mathcal{B}(\bar{\lambda}, \bar{w}) := D_\lambda F(\lambda^*, u^*)\,\bar{\lambda} + D_u F(\lambda^*, u^*)[H\bar{w}],
$$

assume that $\mathcal{B}$ is **onto** $\mathcal{V}$, and let $K > 0$ satisfy

$$
K \,\bigl\|\mathcal{B}(\bar{\lambda}, \bar{w})\bigr\|_{\mathcal{V}} \ge \max\bigl\{|\bar{\lambda}|, \|\bar{w}\|_{\mathcal{W}}\bigr\} \qquad \text{for all } \bar{\lambda} \in \mathbb{R},\ \bar{w} \in \mathcal{W}.
$$

Then $\mathcal{B}$ is a bijection whose inverse has norm at most $K$ for the norm $\max\{|\bar{\lambda}|, \|\bar{w}\|_{\mathcal{W}}\}$; the lower bound alone gives only injectivity and closed range, and surjectivity is needed for the inverse bound (H2) of the constructive implicit function theorem.

Write $\|H\| := \|H\|_{L(\mathcal{W}, \mathcal{U})}$ and define

$$
L_1 := M_1 \|H\|^2 + (M_2 + M_3)\|H\| + M_4, \qquad \ell_x := \min\Bigl\{d_\lambda, \frac{d_u}{\|H\|}\Bigr\} \ \ (\ell_x := d_\lambda \text{ if } H = 0), \qquad \ell_\alpha := \frac{d_u}{\|v^*\|_{\mathcal{U}}} .
$$

**Theorem (Sander–Wanner, Theorem 7).** Suppose $4K^2 \rho L_1 < 1$ and $2K\rho < \ell_x$. Then there exist pairs $(\delta_\alpha, \delta_x)$ with

$$
0 < \delta_\alpha \le \ell_\alpha, \qquad 0 < \delta_x \le \ell_x, \qquad \delta_\alpha \|v^*\|_{\mathcal{U}} + \delta_x \|H\| \le d_u ,
$$

$$
2KL_1 \delta_x + 2K\bigl(M_1 \|H\| + M_3\bigr)\|v^*\|_{\mathcal{U}}\, \delta_\alpha \le 1, \qquad 2K\rho + 2K\sigma \delta_\alpha + 2K M_1 \|v^*\|_{\mathcal{U}}^2 \delta_\alpha^2 \le \delta_x ,
$$

and for every such pair the following holds. For every $\alpha \in \mathbb{R}$ with $|\alpha| \le \delta_\alpha$ there are uniquely determined $\lambda(\alpha) \in \mathbb{R}$ and $w(\alpha) \in \mathcal{W}$ with $|\lambda(\alpha) - \lambda^*| \le \delta_x$, $\|w(\alpha)\|_{\mathcal{W}} \le \delta_x$ and

$$
F\bigl(\lambda(\alpha),\ u^* + \alpha v^* + Hw(\alpha)\bigr) = 0 .
$$

Equivalently, the zeros of $F$ in the set $\{(\lambda, u^* + \alpha v^* + Hw) : |\lambda - \lambda^*| \le \delta_x,\ |\alpha| \le \delta_\alpha,\ \|w\|_{\mathcal{W}} \le \delta_x\}$ are exactly the points $(\lambda(\alpha), u(\alpha))$ with $u(\alpha) := u^* + \alpha v^* + Hw(\alpha)$. If $F$ is $k$ times continuously Fréchet differentiable, so is $\alpha \mapsto (\lambda(\alpha), u(\alpha))$.

Large validated pieces need small $\sigma$, that is, an accurate approximate kernel vector $v^*$. The theorem itself does not assert that a fold occurs; the [extended-system characterization](extended-system-characterization-of-saddle-node-points.md) certifies the fold point, while this theorem validates the branch through it.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Constructive implicit function theorem](constructive-implicit-function-theorem.md)

## Sources

- E. Sander and T. Wanner, *Validated saddle-node bifurcations and applications to lattice dynamical systems*, SIAM J. Appl. Dyn. Syst. 15(3) (2016), 1690–1733, Section 2.2, assumption (A), (15)–(16), and Section 2.3, (24)–(30), Theorem 7 with its proof and Remark 2, [DOI:10.1137/16M1061011](https://doi.org/10.1137/16M1061011). Surjectivity of the bordered operator is stated here as an explicit hypothesis next to (26); it is automatic when $\mathcal{V}$ and $\mathbb{R} \times \mathcal{W}$ have the same finite dimension, as in the source's lattice applications.
