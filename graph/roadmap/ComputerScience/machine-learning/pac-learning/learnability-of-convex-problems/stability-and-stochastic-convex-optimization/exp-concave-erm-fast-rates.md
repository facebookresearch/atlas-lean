# Fast rates for exp-concave empirical risk minimization

For exp-concave and smooth losses over a bounded domain in $\mathbb{R}^d$, empirical risk minimization with a small regularizer achieves expected excess risk of order $d/n$ without logarithmic factors.

Let $\mathcal{W} \subseteq \mathbb{R}^d$ be a closed convex set of diameter $D_{\mathcal{W}}$, $\mathcal{D}$ a distribution over instances $z$, and $f(\cdot, z)$, for every $z$, $\alpha$-exp-concave with a fixed $\alpha > 0$ ($w \mapsto e^{-\alpha f(w,z)}$ concave), $\beta$-smooth and with values in $[0, C]$ on $\mathcal{W}$. Let $F(w) = \mathbb{E}_{z \sim \mathcal{D}}f(w, z)$, let $z_1, \dots, z_n$ be i.i.d. from $\mathcal{D}$, and let $\hat w$ minimize $\frac1n\sum_if(w, z_i) + \frac1nR(w)$ over $\mathcal{W}$, where $R$ is $1$-strongly convex on $\mathcal{W}$ with range $\sup_{\mathcal{W}}R - \inf_{\mathcal{W}}R \le B$ (for example $R(w) = \frac12\|w - w_0\|^2$ with $w_0 \in \mathcal{W}$ and $B = D_{\mathcal{W}}^2/2$).

**Theorem (Koren-Levy).** There is an absolute constant $K$ such that

$$
\mathbb{E}\big[F(\hat w)\big] - \min_{w \in \mathcal{W}}F(w) \le K\Big( \frac{1 + \beta}{\alpha} + C \Big)\frac{d}{n} + \frac{B}{n},
$$

with no $\log n$ factor; the expectation is over the i.i.d. sample. The term $1/\alpha$ is needed. Take $d = \alpha = 1$, $a = n^{-1/2}$, $|w| \le \sqrt a$, a fair sign $z$, $f(w, z) = \log\frac{1 + a}{1 + \sqrt a\,zw}$ and $R(w) = w^2/2$. Then $\beta$, $C$ and $B$ tend to zero as $n\to\infty$, but $n$ times the expected excess risk does not.

## Expansion

Exp-concavity gives a quadratic lower bound $f(w) \ge f(u) + \nabla f(u)^\top(w-u) + \frac{\gamma}{2}(\nabla f(u)^\top(w - u))^2$, which makes the empirical objective strongly convex in the local norm $\|\cdot\|_{H}$ with $H$ the sum of gradient outer products plus a positive multiple of the identity from the regularizer, so that $H$ is invertible even when all gradients vanish. Replace-one stability of $\hat w$ is then bounded in the dual local norm by a sum of leverage-type terms $\nabla f_i^\top H^{-1} \nabla f_i$, whose total is at most $d$; together with the curvature and smoothness factors, which this sum alone omits, that gives average stability $O\big(\big(\frac{1+\beta}{\alpha} + C\big)\frac dn\big)$; the replace-one identity converts stability into excess risk. A good expansion adds pages for the exp-concave quadratic lower bound in local norms and the leverage-sum identity.

## Depends on

- [Quadratic lower bound for exp-concave functions](../../../online-learning-and-boosting/quadratic-lower-bound-for-exp-concave-functions.md)
- [On-average replace-one stability](../../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)

## Proof depends on

- [Quadratic lower bound for exp-concave functions](../../../online-learning-and-boosting/quadratic-lower-bound-for-exp-concave-functions.md)
- [On-average replace-one stability](../../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)
- [Online Newton Step for exp-concave losses](../../../online-learning-and-boosting/online-convex-optimization-algorithms/ons-regret-le-hazan.md)

## Sources

- Tomer Koren, Kfir Levy, *Fast rates for exp-concave empirical risk minimization*, Advances in Neural Information Processing Systems 28 (NIPS 2015) (2015), Theorem 1 (expected excess risk of regularized ERM for exp-concave smooth losses). [https://proceedings.neurips.cc/paper_files/paper/2015/hash/acf4b89d3d503d8252c9c4ba75ddbf6d-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2015/hash/acf4b89d3d503d8252c9c4ba75ddbf6d-Abstract.html)
