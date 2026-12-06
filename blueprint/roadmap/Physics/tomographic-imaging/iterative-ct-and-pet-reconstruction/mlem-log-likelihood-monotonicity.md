# Nonnegativity, count conservation, and log-likelihood monotonicity of MLEM

Starting from a positive activity vector, every Shepp–Vardi MLEM iteration preserves nonnegativity and total expected counts and increases the PET Poisson log-likelihood, with equality if and only if the iterate is a fixed point.

**Theorem.** Under the [PET Poisson emission model](pet-poisson-emission-model.md) with nonnegative system matrix $P \in \mathbb{R}_{\ge 0}^{m \times n}$, positive sensitivities $s_j = \sum_{i=1}^m P_{ij} > 0$, and observed counts $y \in \mathbb{N}^m$ with $\sum_{i=1}^m y_i > 0$, assume $\sum_{j=1}^n P_{ij} > 0$ for every detector $i$ with $y_i > 0$. Let $x^{(k)} \in \mathbb{R}_{>0}^n$ be a strictly positive iterate, and let $x^{(k+1)}$ be the [Shepp–Vardi MLEM update](shepp-vardi-mlem-update.md).

**1. (Nonnegativity and count conservation.)** The iterate satisfies $x^{(k+1)} \in \mathbb{R}_{\ge 0}^n$, preserves $(P x^{(k+1)})_i > 0$ for every $i$ with $y_i > 0$, and obeys exact total-count conservation:

$$\sum_{j=1}^n s_j\,x_j^{(k+1)} = \sum_{i=1}^m (P x^{(k+1)})_i = \sum_{i=1}^m y_i.$$

**2. (Monotone log-likelihood ascent.)** The Poisson log-likelihood satisfies $\ell(x^{(k+1)}) \ge \ell(x^{(k)})$, with equality if and only if $x^{(k+1)} = x^{(k)}$.

**Proof sketch.** Since $x_j^{(k)} > 0$, $s_j > 0$, $P_{ij} \ge 0$, and $(P x^{(k)})_i > 0$ whenever $y_i > 0$, every $x_j^{(k+1)} \ge 0$. Moreover, if $y_i > 0$, then some $j$ has $P_{ij} > 0$, so $x_j^{(k+1)} > 0$ and $(P x^{(k+1)})_i \ge P_{ij} x_j^{(k+1)} > 0$. Multiplying the update by $s_j$ and summing over $j$ exchanges the finite sums:

$$\sum_{j=1}^n s_j\,x_j^{(k+1)} = \sum_{i : y_i > 0} y_i\,\frac{\sum_{j=1}^n P_{ij} x_j^{(k)}}{(P x^{(k)})_i} = \sum_{i=1}^m y_i,$$

proving (1). For (2), define nonnegative weights $w_{ij} = P_{ij} x_j^{(k)} / (P x^{(k)})_i$ summing to $1$ for each $i$ with $y_i > 0$. By concavity of $\ln$,

$$\ln\frac{(P x^{(k+1)})_i}{(P x^{(k)})_i} = \ln\left(\sum_{j=1}^n w_{ij}\,\frac{x_j^{(k+1)}}{x_j^{(k)}}\right) \ge \sum_{j=1}^n w_{ij}\,\ln\frac{x_j^{(k+1)}}{x_j^{(k)}}.$$

Multiplying by $y_i$, summing over $i$ with $y_i > 0$, and substituting $s_j x_j^{(k+1)} = x_j^{(k)} \sum_i P_{ij} y_i / (P x^{(k)})_i$ gives

$$\ell(x^{(k+1)}) - \ell(x^{(k)}) \ge \sum_{j=1}^n s_j\left(x_j^{(k+1)} \ln\frac{x_j^{(k+1)}}{x_j^{(k)}} - x_j^{(k+1)} + x_j^{(k)}\right).$$

Since $u \ln(u/v) - u + v \ge 0$ for all $u \ge 0$ and $v > 0$ with equality if and only if $u = v$, and $s_j > 0$, we obtain $\ell(x^{(k+1)}) \ge \ell(x^{(k)})$ with equality iff $x^{(k+1)} = x^{(k)}$.

## Depends on

- [Poisson emission tomography observation model](pet-poisson-emission-model.md)
- [Shepp–Vardi MLEM multiplicative update](shepp-vardi-mlem-update.md)

## Proof depends on

- [Poisson emission tomography observation model](pet-poisson-emission-model.md)
- [Shepp–Vardi MLEM multiplicative update](shepp-vardi-mlem-update.md)

## Sources

- L. A. Shepp and Y. Vardi, "Maximum likelihood reconstruction for emission tomography", *IEEE Transactions on Medical Imaging* 1(2) (1982), 113–122, Section II (count preservation and monotonic ascent via EM), <https://doi.org/10.1109/TMI.1982.4307558>.
- Y. Vardi, L. A. Shepp, and L. Kaufman, "A statistical model for positron emission tomography", *Journal of the American Statistical Association* 80(389) (1985), 8–20, Section 2 (concavity proof of monotonic ascent), <https://doi.org/10.1080/01621459.1985.10477119>.
- K. Lange and R. Carson, "EM reconstruction algorithms for emission and transmission tomography", *Journal of Computer Assisted Tomography* 8(2) (1984), 306–316, <https://pubmed.ncbi.nlm.nih.gov/6608535/>.
