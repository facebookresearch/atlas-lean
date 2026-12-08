# Models and admissible models for a regularity structure

A model $Z = (\Pi, \Gamma)$ realizes the abstract symbols of a regularity structure $\mathscr{T}$ as concrete distributions $\Pi_x \tau \in \mathcal{S}'(\mathbb{R}^d)$ anchored at each space-time point $x$, linked across base points by algebraic re-expansion maps $\Gamma_{xy} \in G$ satisfying analytic scaling bounds.

Let $\mathscr{T} = (A, T, G)$ be a regularity structure, fix a space-time scaling $\mathfrak{s} \in \mathbb{N}_{>0}^d$ with scaled metric $\|x - y\|_{\mathfrak{s}} := \sum_{i=1}^d |x_i - y_i|^{1/\mathfrak{s}_i}$ and scaled dimension $|\mathfrak{s}| := \sum_{i=1}^d \mathfrak{s}_i$, and let $r > |\min A|$ be an integer. Denote by $\mathcal{B}_r$ the set of smooth test functions $\varphi \in C^r_c(B_{\mathfrak{s}}(0, 1))$ with $\|\varphi\|_{C^r} \le 1$, and set $\varphi_x^\lambda(y) := \lambda^{-|\mathfrak{s}|} \varphi(\lambda^{-\mathfrak{s}}(y - x))$.

A **model** for $\mathscr{T}$ on $(\mathbb{R}^d, \mathfrak{s})$ is a pair $Z = (\Pi, \Gamma)$ of maps $x \mapsto \Pi_x \in \mathcal{L}(T, \mathcal{S}'(\mathbb{R}^d))$ and $(x, y) \mapsto \Gamma_{xy} \in G$ satisfying:

1. *(Algebraic Chen relations.)* $\Gamma_{xx} = \mathrm{id}_T$, $\Gamma_{xy}\Gamma_{yz} = \Gamma_{xz}$, and $\Pi_x \Gamma_{xy} = \Pi_y$ for all $x, y, z \in \mathbb{R}^d$.
2. *(Analytic scaling bounds.)* For every $\gamma \in \mathbb{R}$ and every compact $K \subset \mathbb{R}^d$,

$$
\|\Pi\|_{\gamma; K} := \sup_{x \in K} \sup_{\lambda \in (0, 1]} \sup_{\varphi \in \mathcal{B}_r} \sup_{\alpha < \gamma} \sup_{\substack{\tau \in T_\alpha \\ \|\tau\|_\alpha \le 1}} \lambda^{-\alpha} \bigl|\langle \Pi_x \tau, \varphi_x^\lambda \rangle\bigr| < \infty,
$$

and

$$
\|\Gamma\|_{\gamma; K} := \sup_{\substack{x, y \in K \\ \|x - y\|_{\mathfrak{s}} \le 1}} \sup_{\beta < \alpha < \gamma} \sup_{\substack{\tau \in T_\alpha \\ \|\tau\|_\alpha \le 1}} \frac{\|\Gamma_{xy} \tau\|_\beta}{\|x - y\|_{\mathfrak{s}}^{\alpha - \beta}} < \infty.
$$

When $\mathscr{T}$ contains the polynomial sub-structure and an abstract integration map $\mathcal{I}$ of order $\beta > 0$ associated with a singular kernel $K$ (such as the truncated heat kernel, $\beta = 2$), a model is **admissible** (with respect to $K$) if $(\Pi_x X^k)(y) = (y - x)^k$ and $(\Pi_x \mathcal{I}\tau)(y) = (K * \Pi_x \tau)(y) - \sum_{|k|_{\mathfrak{s}} < |\tau| + \beta} \frac{(y - x)^k}{k!} (D^k K * \Pi_x \tau)(x)$ for every $\tau$ in the domain of $\mathcal{I}$.

## Depends on

- [Hairer's regularity structure $(A, T, G)$](hairer-regularity-structure-definition.md)
- [Paley–Wiener–Schwartz theorem](../../../../Analysis/distributions/oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)

## Proof depends on

- [Hairer's regularity structure $(A, T, G)$](hairer-regularity-structure-definition.md)
- [Paley–Wiener–Schwartz theorem](../../../../Analysis/distributions/oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 2.3 (Definition 2.17), Section 5 (Definition 5.19), and Section 8.3 (Definition 8.29), [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 13, Definition 13.5, and Chapter 14, Definition 14.23, [Springer](https://doi.org/10.1007/978-3-030-41556-3). Locators are those of the authors' copy at https://www.hairersoft.com/hairer/notes/RoughPaths.pdf.
