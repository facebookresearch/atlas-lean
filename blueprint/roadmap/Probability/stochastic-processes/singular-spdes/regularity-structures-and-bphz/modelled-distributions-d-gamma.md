# Modelled distributions $\mathcal{D}^\gamma(\Gamma)$ and singular weighted spaces $\mathcal{D}^{\gamma, \eta}$

Modelled distributions $f \in \mathcal{D}^\gamma(\Gamma)$ are local $T_{<\gamma}$-valued jets whose base-point increments $f(x) - \Gamma_{xy} f(y)$ vanish to order $\|x - y\|_{\mathfrak{s}}^{\gamma - \beta}$ in each homogeneous component $\beta < \gamma$.

Let $\mathscr{T} = (A, T, G)$ be a regularity structure, let $Z = (\Pi, \Gamma)$ be a model on $(\mathbb{R}^d, \mathfrak{s})$, and let $\gamma \in \mathbb{R}$. The space of **modelled distributions** $\mathcal{D}^\gamma(\Gamma)$ consists of all functions $f : \mathbb{R}^d \to T_{<\gamma}$ such that for every compact $K \subset \mathbb{R}^d$, the seminorm

$$
\|f\|_{\gamma; K} := \sup_{x \in K} \sup_{\beta < \gamma} \|f(x)\|_\beta + \sup_{\substack{x, y \in K \\ 0 < \|x - y\|_{\mathfrak{s}} \le 1}} \sup_{\beta < \gamma} \frac{\|f(x) - \Gamma_{xy} f(y)\|_\beta}{\|x - y\|_{\mathfrak{s}}^{\gamma - \beta}} < \infty.
$$

To treat initial-value problems on a space-time slab with singular initial data at the hyperplane $P = \{t = 0\}$, set $|x|_P := |t|^{1/\mathfrak{s}_0} \wedge 1$, $|x, y|_P := |x|_P \wedge |y|_P$, and for compact $K \subset \mathbb{R}^d$ write $K_P := \{x \in K : |x|_P > 0\}$. For $\eta \in \mathbb{R}$, the **weighted space** $\mathcal{D}^{\gamma, \eta}(\Gamma)$ consists of all maps $f : \mathbb{R}^d \setminus P \to T_{<\gamma}$ with finite seminorm

$$
\|f\|_{\gamma, \eta; K} := \sup_{x \in K_P} \sup_{\beta < \gamma} \frac{\|f(x)\|_\beta}{|x|_P^{(\eta - \beta) \wedge 0}} + \sup_{\substack{x, y \in K_P \\ 0 < \|x - y\|_{\mathfrak{s}} \le 1 \wedge |x, y|_P}} \sup_{\beta < \gamma} \frac{\|f(x) - \Gamma_{xy} f(y)\|_\beta}{\|x - y\|_{\mathfrak{s}}^{\gamma - \beta}\, |x, y|_P^{\eta - \gamma}} < \infty.
$$

Together with the distance $\|f; \bar{f}\|_{\gamma; K}$ comparing modelled distributions over two distinct models $Z$ and $\bar{Z}$, these spaces form the Banach-bundle setting in which abstract products, compositions, and fixed-point equations are formulated.

## Depends on

- [Models and admissible models for a regularity structure](admissible-models-for-a-regularity-structure.md)

## Proof depends on

- [Models and admissible models for a regularity structure](admissible-models-for-a-regularity-structure.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 3.1 (Definition 3.1) and Section 6 (Definition 6.2), [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 13, Definition 13.10, [Springer](https://doi.org/10.1007/978-3-030-41556-3).
