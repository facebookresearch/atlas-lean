# Constructive implicit function theorem

A quantitative implicit function theorem around an approximate solution: if the residual of $G(\alpha, x) = 0$ at $(\alpha^*, x^*)$ is small compared with the bound on the inverse of $D_x G(\alpha^*, x^*)$ and the Lipschitz constant of $D_x G$, then explicit windows in $\alpha$ and $x$ contain a unique branch $\alpha \mapsto x(\alpha)$ of exact solutions.

**Setting.** Let $\mathcal{P}$, $\mathcal{X}$ and $\mathcal{Y}$ be Banach spaces and let $G : \mathcal{P} \times \mathcal{X} \to \mathcal{Y}$ be [Fréchet differentiable](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), with partial derivatives $D_x G$ and $D_\alpha G$. Let $(\alpha^*, x^*) \in \mathcal{P} \times \mathcal{X}$ and assume:

- **(H1)** $\|G(\alpha^*, x^*)\|_{\mathcal{Y}} \le \rho$ for a constant $\rho > 0$;
- **(H2)** $D_x G(\alpha^*, x^*) \in L(\mathcal{X}, \mathcal{Y})$ is bijective and $\|D_x G(\alpha^*, x^*)^{-1}\|_{L(\mathcal{Y}, \mathcal{X})} \le K$;
- **(H3)** there are constants $L_1, L_2, \ell_x > 0$ and $\ell_\alpha \ge 0$ such that $\|D_x G(\alpha, x) - D_x G(\alpha^*, x^*)\|_{L(\mathcal{X}, \mathcal{Y})} \le L_1 \|x - x^*\|_{\mathcal{X}} + L_2 \|\alpha - \alpha^*\|_{\mathcal{P}}$ whenever $\|x - x^*\|_{\mathcal{X}} \le \ell_x$ and $\|\alpha - \alpha^*\|_{\mathcal{P}} \le \ell_\alpha$;
- **(H4)** there are constants $L_3, L_4 > 0$ such that $\|D_\alpha G(\alpha, x^*)\|_{L(\mathcal{P}, \mathcal{Y})} \le L_3 + L_4 \|\alpha - \alpha^*\|_{\mathcal{P}}$ whenever $\|\alpha - \alpha^*\|_{\mathcal{P}} \le \ell_\alpha$.

**Theorem (Sander–Wanner, Theorem 1).** Suppose

$$
4K^2 \rho L_1 < 1 \qquad \text{and} \qquad 2K\rho < \ell_x .
$$

Then there exist pairs $(\delta_\alpha, \delta_x)$ with $0 \le \delta_\alpha \le \ell_\alpha$ and $0 < \delta_x \le \ell_x$ satisfying

$$
2KL_1 \delta_x + 2KL_2 \delta_\alpha \le 1 \qquad \text{and} \qquad 2K\rho + 2KL_3 \delta_\alpha + 2KL_4 \delta_\alpha^2 \le \delta_x ,
$$

and for every such pair the following hold.

1. For every $\alpha \in \mathcal{P}$ with $\|\alpha - \alpha^*\|_{\mathcal{P}} \le \delta_\alpha$ there is exactly one $x(\alpha) \in \mathcal{X}$ with $\|x(\alpha) - x^*\|_{\mathcal{X}} \le \delta_x$ and $G(\alpha, x(\alpha)) = 0$; that is, the zeros of $G$ in the closed window $\{\|\alpha - \alpha^*\|_{\mathcal{P}} \le \delta_\alpha,\ \|x - x^*\|_{\mathcal{X}} \le \delta_x\}$ are exactly the points of the graph of $\alpha \mapsto x(\alpha)$.
2. For every $(\alpha, x)$ in that window, $D_x G(\alpha, x)$ is bijective with bounded inverse.
3. If $G$ is $k$ times continuously Fréchet differentiable, so is $\alpha \mapsto x(\alpha)$.

With $\delta_\alpha = 0$ the theorem needs neither (H4) nor the constant $L_2$ (take $\ell_\alpha = 0$ in (H3)); it then encloses a unique zero of $G(\alpha^*, \cdot)$ in every closed ball about $x^*$ of radius $\delta_x$ with $2K\rho \le \delta_x \le \min\{1/(2KL_1), \ell_x\}$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Sources

- E. Sander and T. Wanner, *Validated saddle-node bifurcations and applications to lattice dynamical systems*, SIAM J. Appl. Dyn. Syst. 15(3) (2016), 1690–1733, Section 2.1, hypotheses (H1)–(H4), (2)–(8), Theorem 1 with its proof, and Remark 3, [DOI:10.1137/16M1061011](https://doi.org/10.1137/16M1061011).
