# Limit law for the number of fixed-size components in a subcritical composition

Let $g$ and $h$ be power series with nonnegative real coefficients and positive radii of convergence, with $h(0)=0$, such that the composition schema $g(u\,h(z))$ is subcritical. Assume that $h$ is Delta-analytic at its finite radius $\rho$ and that

$$h(z)=\tau-c\left(1-\frac z\rho\right)^{\lambda}+o\!\left(\left|1-\frac z\rho\right|^{\lambda}\right)\qquad(z\to\rho\ \text{in that Delta domain}),$$

for real constants $c>0$ and $0<\lambda<1$, where $\tau=\tau_h$ and the power is the principal branch. Assume also $g'(\tau)\ne0$. Fix an integer $m\ge1$, let $h_m=[z^m]h(z)$, and put $s=h_m\rho^m$. For integers $n,k\ge0$ let

$$f_{n,k}=[z^nu^k]\,g\bigl(h(z)+(u-1)h_mz^m\bigr),\qquad f_n=\sum_{k\ge0}f_{n,k}=[z^n]\,g(h(z)).$$

Then $f_n>0$ for all sufficiently large $n$, and for every integer $k\ge0$ the ratio $f_{n,k}/f_n$ tends to the coefficient $r_k$ of $u^k$ in

$$r(u)=\frac{g'\bigl(\tau+(u-1)s\bigr)}{g'(\tau)}\qquad(|u|\le1).$$

The $r_k$ are nonnegative with sum $1$. For the three outer functions below, with $a=s/(1-\tau+s)$ in the first and third cases:

- $g(w)=1/(1-w)$ and $\tau<1$: $r(u)=\bigl((1-a)/(1-au)\bigr)^2$, that is $r_k=(k+1)(1-a)^2a^k$;
- $g(w)=e^w$: $r(u)=e^{s(u-1)}$, that is $r_k=e^{-s}s^k/k!$;
- $g(w)=\log\bigl(1/(1-w)\bigr)$ and $\tau<1$: $r(u)=(1-a)/(1-au)$, that is $r_k=(1-a)a^k$.

## Depends on

- [Criticality of a composition schema](composition-criticality.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Transfer of an expansion at one singularity](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)
- [Convergence from probability generating functions](../gaussian-and-discrete-schemas/pgf-continuity.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: §IX.3, bivariate series for components of a fixed size and its singular expansion, Eq. (19), pp. 632–633; Proposition IX.3 and its proof, p. 633; the three outer functions, Eq. (18), and the subcriticality conditions in Proposition IX.2, p. 631. The denominator estimate is Eq. (15), p. 630. Figure IX.5, p. 621, gives the three mass functions; the Poisson generating function here follows the exponential substitution specified in the proof of Proposition IX.3, not the Poisson generating-function entry in that figure.
