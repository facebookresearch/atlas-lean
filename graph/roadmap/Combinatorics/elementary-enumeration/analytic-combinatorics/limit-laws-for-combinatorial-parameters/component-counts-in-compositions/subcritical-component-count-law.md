# Limit law for the number of components in a subcritical composition

Let $g(w)=\sum_{k\ge0}g_kw^k$ and $h$ be power series with nonnegative real coefficients and positive radii of convergence, with $h(0)=0$, such that the composition schema $g(u\,h(z))$ is subcritical. Assume that the radius $\rho=\rho_h$ of $h$ is finite, that $h$ is Delta-analytic at $\rho$, and that for real constants $c>0$ and $0<\lambda<1$,

$$h(z)=\tau-c\left(1-\frac z\rho\right)^{\lambda}+o\!\left(\left|1-\frac z\rho\right|^{\lambda}\right)\qquad(z\to\rho\ \text{in that Delta domain}),$$

where $\tau=\tau_h$ is the radial limit of $h$ at $\rho$ and the power is the principal branch. Assume also $g'(\tau)\ne0$.

For integers $n,k\ge0$ put

$$f_{n,k}=[z^nu^k]\,g(u\,h(z))=g_k\,[z^n]h(z)^k,\qquad f_n=\sum_{k\ge0}f_{n,k}=[z^n]\,g(h(z)).$$

Then $f_n>0$ for all sufficiently large $n$, and for every integer $k\ge0$,

$$\lim_{n\to\infty}\frac{f_{n,k}}{f_n}=q_k,\qquad q_k=\frac{k\,g_k\,\tau^{k-1}}{g'(\tau)}.$$

The numbers $q_k$ form a law on $\mathbb Z_{\ge0}$ (with $q_0=0$) whose probability generating function is

$$q(u)=\sum_{k\ge0}q_ku^k=\frac{u\,g'(\tau u)}{g'(\tau)}\qquad(|u|\le1).$$

## Depends on

- [Criticality of a composition schema](composition-criticality.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Transfer of an expansion at one singularity](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)
- [Convergence from probability generating functions](../gaussian-and-discrete-schemas/pgf-continuity.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: §IX.3, Eq. (14), Definition IX.2 and Proposition IX.1 with its proof, Eqs. (15)–(16), pp. 629–630. The source writes $c\in\mathbb R^+$; the statement takes $c>0$, which its Eq. (15) needs for a nonzero leading term, and the source's formulas divide by $g'(\tau)$.
