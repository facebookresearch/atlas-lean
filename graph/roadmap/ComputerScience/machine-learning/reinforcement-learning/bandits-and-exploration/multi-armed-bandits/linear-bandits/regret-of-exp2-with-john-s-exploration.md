# Regret of Exp2 with John's exploration

Let $d \ge 1$ and let $\mathcal K \subset \mathbb R^d$ be a set of $N \ge 2$ points such that the closed
Euclidean unit ball has the least volume among the ellipsoids that contain the convex hull of $\mathcal K$. Let
$n \ge 1$ and let $\ell_1, \dots, \ell_n \in \mathbb R^d$ be loss vectors fixed before play, with
$|\langle x, \ell_t \rangle| \le 1$ for every $x \in \mathcal K$ and every $t$. For all $\eta > 0$ and $0 < \gamma \le 1$ with
$\eta d \le \gamma$, the points $X_t$ played by [Exp2 with John's exploration](exp2-with-john-s-exploration.md) with
parameters $\eta$ and $\gamma$ satisfy

$$
\mathbb E \sum_{t=1}^{n} \langle X_t, \ell_t \rangle - \min_{x \in \mathcal K} \sum_{t=1}^{n} \langle x, \ell_t \rangle
\le 2 \gamma n + \frac{\ln N}{\eta} + \eta\, n d ,
$$

where $\ln$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md). In
particular, if $n \ge d \ln N / 3$, then $\eta = \sqrt{\ln N / (3 n d)}$ and $\gamma = \eta d$ satisfy these conditions
and give

$$
\mathbb E \sum_{t=1}^{n} \langle X_t, \ell_t \rangle - \min_{x \in \mathcal K} \sum_{t=1}^{n} \langle x, \ell_t \rangle
\le 2 \sqrt{3 n d \ln N} ,
$$

where $\sqrt{\cdot}$ is the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Depends on

- [Exp2 with John's exploration](exp2-with-john-s-exploration.md)
- [Ellipsoid with centre $a$ and matrix $A$](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Exp2 with John's exploration](exp2-with-john-s-exploration.md)
- [John's theorem for the minimal-volume enclosing ellipsoid](../../../../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-for-the-minimal-volume-enclosing-ellipsoid.md)
- [Taking out what is known](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Spectral theorem for normal matrices](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.1, Theorem 5.2, p. 67, and its proof, pp. 67–68, which writes the bound $\eta \langle x, \tilde \ell_t \rangle \le \eta d / \gamma \le 1$ without the absolute value (p. 68). The source takes $\eta, \gamma > 0$ with $\eta d \le \gamma$; the statement also takes $\gamma \le 1$, and gives the tuned bound for $n \ge d \ln N / 3$. The source works under the bounded loss assumption on a set $\mathcal K$ that spans $\mathbb R^d$, rewritten so that the minimal-volume ellipsoid enclosing its convex hull is the unit ball of an inner product (pp. 65–66); the statement takes $\mathcal K$ in that position, with the Euclidean inner product and the bounded loss assumption there, and losses fixed before play. The source attributes the result to Bubeck, Cesa-Bianchi and Kakade (2012) (Section 5.6, p. 84).
- S. Bubeck, N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online Linear Optimization with Bandit Feedback*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and Conference Proceedings 23 (2012); the version read is arXiv:1202.3079v1, Section 3, Theorem 4 and its proof, which bounds $\eta |\langle x, \tilde \ell_t \rangle| \le \eta d / \gamma \le 1$, with the absolute value.
