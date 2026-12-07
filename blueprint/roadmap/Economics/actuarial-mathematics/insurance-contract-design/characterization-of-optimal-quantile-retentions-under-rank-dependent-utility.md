# Characterization of optimal quantile retentions under rank-dependent utility

Let a random loss $X \ge 0$ be supported in $[0, M]$, $M > 0$, with strictly increasing distribution function $F_X$ and absolutely continuous quantile function $F_X^{-1}(t) = \inf\{x \ge 0 : F_X(x) \ge t\}$ on $[0, 1]$. On $(0, 1)$ this is the [quantile function](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of the law of $X$; at $t = 1$ the source's convention gives the right end of the support, not the value $0$ that page assigns outside $(0, 1)$. Let $u : [0, \infty) \to [0, \infty)$ be strictly increasing and continuously differentiable with $u'$ nonincreasing (the source's Section 4 applies the result to $u(x) = x$). Let $T : [0, 1] \to [0, 1]$ be continuous, strictly increasing and onto, twice differentiable on $(0, 1)$, and inverse-S shaped: for some $b \in (0, 1)$, $T'$ is strictly decreasing on $(0, b)$ and strictly increasing on $(b, 1)$, with $T'(0+) > 1$ and $T'(1-) = +\infty$. Fix $\Delta > 0$, a multiplier $\lambda \ge 0$ and $W_\Delta > M$; in the source $W_\Delta = W_0 - \pi$ for an initial wealth $W_0$ and a premium $0 < \pi < (1 + \rho)E[X]$, and its condition (9), $W_0 - (1 + \rho)E[X] - M \ge 0$, gives $W_\Delta - M > 0$, which keeps $W_\Delta - G(z)$ in the domain of $u$. Let

$$\mathcal G = \bigl\{ G : [0, 1] \to \mathbb R \text{ absolutely continuous},\ G(0) = 0,\ 0 \le G'(z) \le (F_X^{-1})'(z) \text{ for almost every } z \bigr\},$$

and for $G \in \mathcal G$ let

$$U_\Delta(\lambda, G) = \int_0^1 \bigl[ u(W_\Delta - G(z))\, T'(z) + \lambda G(z) \bigr]\, dz - \lambda \Delta .$$

For $\tilde G \in \mathcal G$ put

$$N_\lambda(z) = \int_z^1 \bigl[ \lambda - u'(W_\Delta - \tilde G(t))\, T'(t) \bigr]\, dt$$

for $z \in [0, 1]$. Then $\tilde G$ maximizes $U_\Delta(\lambda, \cdot)$ over $\mathcal G$ if and only if, for almost every $z \in [0, 1]$,

$$\tilde G'(z) = 0 \ \text{ where } N_\lambda(z) < 0, \qquad \tilde G'(z) = (F_X^{-1})'(z) \ \text{ where } N_\lambda(z) > 0;$$

where $N_\lambda(z) = 0$ the derivative is only required to lie in $[0, (F_X^{-1})'(z)]$, as for every member of $\mathcal G$.

This is the source's problem (13), the Lagrangian form, with multiplier $\lambda$ for the constraint $\int_0^1 G \ge \Delta$, of its quantile formulation (11) of optimal insurance under rank-dependent utility with indemnity and retention both nondecreasing in the loss; the passage from the insurance problem to $\mathcal G$ is the source's Lemma 2.2, which this page does not use.

## Depends on

- [Quantile function of a real measure](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): $F_X^{-1}$ on $(0, 1)$.
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the members of $\mathcal G$ and the quantile function $F_X^{-1}$.

## Proof depends on

- [First-order condition for convexity](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md): applied to $-u$, it gives $u(w) - u(v) \ge u'(w)(w - v)$ for the concave $u$, the inequality behind both directions of the proof.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): exchanging the order of integration over the triangle $0 \le t \le z \le 1$ turns $\int_0^1 [u'(W_\Delta - \tilde G)T' - \lambda](\tilde G - G)$ into $\int_0^1 N_\lambda (G' - \tilde G')$.
- [Concavity from an antitone derivative](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/concavity-from-a-nonincreasing-derivative.md): applied with $D = [0, \infty)$ to any extension of $u$ to $\mathbb R$; $u$ is continuous on $D$, differentiable on $(0, \infty)$ with $u'$ nonincreasing there, hence concave on $D$, so the first-order condition applies to $-u$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): every member of $\mathcal G$ is absolutely continuous on $[0, 1]$, hence on each $[0, z]$, so $G(z) - \tilde G(z) = \int_0^z (G' - \tilde G')$ with $G(0) = \tilde G(0) = 0$, which the exchange of integrals above needs.

The necessity direction also takes the limit $\varepsilon \downarrow 0$ of difference quotients along $G_\varepsilon = (1 - \varepsilon)\tilde G + \varepsilon G$, bounded through the monotonicity of $u'$ on $[W_\Delta - M, W_\Delta]$.

## Sources

- Z. Q. Xu, X. Y. Zhou and S. C. Zhuang, "Optimal insurance under rank-dependent utility and incentive compatibility", *Mathematical Finance* 29(2):659–692, 2019, <https://doi.org/10.1111/mafi.12185>; accepted manuscript dated 21 January 2017, Section 2 (Assumptions 2.1–2.3, problems (6), (10), (11) and (13), Lemma 2.2), Section 3 (equations (14)–(16), Theorem 3.1) and the proof of Theorem 3.1 in the appendix.
