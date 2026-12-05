# Hermite's interpolation formula on circles

Let $S \ge 1$ and $T \ge 1$ be integers, $\varepsilon$ a real number with $0 < \varepsilon < 1/2$,
$P = \prod_{j = 1 - S}^{S - 1} (X - j)$ and $Q = P^T$. Let $\Gamma = \{ \zeta \in \mathbb{C} :
\lvert \zeta \rvert = S \}$ and, for $\lvert j \rvert < S$, $\Gamma_j = \{ \zeta \in \mathbb{C} :
\lvert \zeta - j \rvert = 1/2 - \varepsilon \}$, all positively oriented. For every entire function
$f \colon \mathbb{C} \to \mathbb{C}$ and every $z \in \mathbb{C}$ with $\lvert z \rvert < S$ and
$\lvert z - j \rvert > 1/2 - \varepsilon$ for $1 - S \le j \le S - 1$,

$$\frac{f(z)}{Q(z)} = \frac{1}{2 i \pi} \int_\Gamma \frac{f(\zeta)}{Q(\zeta)} \frac{d\zeta}{\zeta -
z} - \frac{1}{2 i \pi} \sum_{j = 1 - S}^{S - 1} \sum_{\ell = 0}^{T - 1} \frac{f^{(\ell)}(j)}{\ell!}
\int_{\Gamma_j} \frac{(\zeta - j)^\ell}{Q(\zeta)} \frac{d\zeta}{\zeta - z}.$$

Gaudron and Rémond start their proof of the [analytic interpolation
lemma](analytic-interpolation.md) from this formula, as Cijsouw and Waldschmidt do. It is the
residue theorem for $\zeta \mapsto f(\zeta) / (Q(\zeta) (\zeta - z))$ on the disc of radius $S$:
its poles inside $\Gamma$ are $z$, with residue $f(z)/Q(z)$, and the integers $j$ with $\lvert j
\rvert < S$, zeros of order $T$ of $Q$, whose residues are the integrals over $\Gamma_j$, where $f$
may be replaced by its Taylor polynomial of degree $T - 1$ at $j$. Gaudron and Rémond assume
$S \ge 2$; the formula holds for every $S \ge 1$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  the proof of Proposition 5.1, p. 15.
