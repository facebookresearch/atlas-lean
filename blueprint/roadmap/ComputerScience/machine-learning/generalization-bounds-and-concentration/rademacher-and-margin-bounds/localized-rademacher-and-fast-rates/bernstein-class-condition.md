# Bernstein class condition for fast excess-risk rates

A loss class satisfies a Bernstein condition with exponent $\beta \in (0, 1]$ and constant $B > 0$ when the second moment of every excess-loss function is controlled by $B$ times the $\beta$-th power of its expected excess risk.

Let $(\mathcal{Z}, P)$ be a probability space, let $\mathcal{H}$ be a hypothesis class, and let $\ell : \mathcal{H} \times \mathcal{Z} \to \mathbb{R}$ be a measurable loss function with population risk $L(h) = \mathbb{E}_P[\ell(h, Z)]$ and a reference predictor $h^*$ satisfying $L(h) \ge L(h^*)$ for all $h \in \mathcal{H}$. Define the excess-loss class $\mathcal{G} = \{g_h = \ell(h, \cdot) - \ell(h^*, \cdot) : h \in \mathcal{H}\}$.

For exponent $\beta \in (0, 1]$ and constant $B > 0$, the pair $(\mathcal{H}, \ell)$ satisfies the **$(B, \beta)$-Bernstein condition** relative to $h^*$ under $P$ if every $g_h \in \mathcal{G}$ is square-integrable and obeys

$$
\mathbb{E}_P\bigl[g_h(Z)^2\bigr] \le B \bigl(\mathbb{E}_P[g_h(Z)]\bigr)^\beta.
$$

The boundary case $\beta = 1$ holds for bounded squared loss on convex classes and for strongly convex Lipschitz losses on convex parameter domains; in binary classification with $0$–$1$ loss relative to the Bayes classifier $h^*$, Tsybakov's low-noise margin condition $\mathbb{P}(|2\eta(X) - 1| \le t) \le C t^\alpha$ for $\alpha > 0$ implies the Bernstein condition with exponent $\beta = \frac{\alpha}{\alpha + 1} \in (0, 1)$.

## Depends on

- [Expected risk](../../risk.md)

## Proof depends on

- [Expected risk](../../risk.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Section 5. <https://doi.org/10.1214/009053605000000282>
- A. B. Tsybakov, *Optimal aggregation of classifiers in statistical learning*, The Annals of Statistics 32(1) (2004), 135–166, Proposition 1. <https://doi.org/10.1214/aos/1079120131>
- P. Massart and É. Nédélec, *Risk bounds for statistical learning*, The Annals of Statistics 34(5) (2006), 2326–2366, Section 2. <https://doi.org/10.1214/009053606000000786>
