# Expectation of a simple function on a box partition

Let $X=(X_1,\ldots,X_D)$ be a measurable real random vector on $(\Omega,\mathcal F,\mathbb P)$, with joint law $P$ and marginal laws $P_d$. Partition $\mathbb R^D$ into finitely many pairwise disjoint boxes $B_1,\ldots,B_M$, $M\ge1$, where
$$
B_m=\prod_{d=1}^D I_{m,d},\qquad I_{m,d}=\{u\in\mathbb R:a_{m,d}<u\le b_{m,d}\},\qquad -\infty\le a_{m,d}<b_{m,d}\le+\infty.
$$
If $f$ is constant with real value $c_m$ on $B_m$, then **for any joint law**
$$
\mathbb E[f(X)]=\sum_{m=1}^M c_m P(B_m).
$$
**If the joint law is the product** $P=\bigotimes_d P_d$, or equivalently if the coordinate random variables are mutually independent, this becomes
$$
\mathbb E[f(X)]=\sum_{m=1}^M c_m\prod_{d=1}^D\bigl(F_d(b_{m,d})-F_d(a_{m,d})\bigr),
$$
where $F_d(u)=\mathbb P(X_d\le u)$, $F_d(-\infty)=0$, and $F_d(+\infty)=1$. Neither formula requires a density.

## Proof

Each coordinate interval is Borel, including a half-line or all of $\mathbb R$. A box is the finite intersection of the inverse images of these intervals under the coordinate projections, so it is Borel too. Exactly one box contains each $x$. Thus $f=\sum_m c_m\mathbf 1_{B_m}$ is measurable and $|f|\le\max_m |c_m|$. Since $P$ is a probability measure, $f$ is integrable even when some $c_m$ are negative. Integrating the finite sum and using $\mathbb E[\mathbf 1_{B_m}(X)]=\mathbb P(X\in B_m)=P(B_m)$ gives the first formula.

For a product law, the mass of a Borel rectangle $\prod_d I_d$ is $\prod_d P_d(I_d)$. Indeed, the defining rectangle rule for two measures assigns $C\times I_D$ the mass $P'(C)P_D(I_D)$, where $P'=\bigotimes_{d<D}P_d$. Taking $C=\prod_{d<D}I_d$ and repeating down to one coordinate gives the finite product. On the original probability space the same step has an event interpretation:
$$
\{X\in B_m\}=\bigcap_d X_d^{-1}(I_{m,d}).
$$
These events are measurable. Mutual independence makes their intersection probability the product of their probabilities, $P_d(I_{m,d})$. More generally, independence gives this equality for **all** Borel coordinate sets; the joint law then equals the product law because Borel rectangles generate the product Borel σ-algebra and determine a probability measure. Conversely the product rectangle rule for all such sets gives precisely mutual independence. Factorization on one chosen partition alone is not that criterion.

For finite $a<b$, subtracting $\{X_d\le a\}$ from $\{X_d\le b\}$ gives $\{a<X_d\le b\}$. The difference $F_d(b)-F_d(a)$ therefore includes the atom at $b$ and excludes the atom at $a$. Because $X_d$ is real-valued, the events $\{X_d\le n\}$ increase to $\Omega$ and $\{X_d\le -n\}$ decrease to $\varnothing$ as $n\to\infty$. Continuity of probability gives the two stated endpoint values. The masses of $(-\infty,b]$, $(a,+\infty)$, and $\mathbb R$ are respectively $F_d(b)$, $1-F_d(a)$, and $1$. Substitution in the product proves the second formula.

For comparison, on a box with finite endpoints the [rectangle increment of the **joint** distribution function](../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/rectangle-value.md) gives the box mass even for dependent coordinates. It is an alternating sum over vertices, not a product of marginal increments.

## Averages on different partitions

Let $T\ge1$ and let $f_t$ have values $c_{t,m}$ on its own partition $B_{t,1},\ldots,B_{t,M_t}$. Write $I_{t,m,d}=(a_{t,m,d},b_{t,m,d}]\cap\mathbb R$ for the coordinate intervals, with the endpoint conventions above. Each $f_t(X)$ is integrable, so linearity and the first formula give
$$
\mathbb E\!\left[\frac1T\sum_{t=1}^T f_t(X)\right]
=\frac1T\sum_{t=1}^T\sum_{m=1}^{M_t}c_{t,m}P(B_{t,m}).
$$
Under the product law, replace each $P(B_{t,m})$ by $\prod_d\bigl(F_d(b_{t,m,d})-F_d(a_{t,m,d})\bigr)$. Each inner sum uses its own boxes: neither a common grid nor independence of the random variables $f_t(X)$ is needed.

## Examples

- **Same marginals, different box mass.** Let $L=(-\infty,0]$, $R=(0,+\infty)$, and take $X=(Z,Z)$ for a fair bit $Z\in\{0,1\}$. The box $L\times L$ has probability $1/2$, not the marginal product $1/4$; $L\times R$ has probability $0$. Taking $f=\mathbf 1_{L\times L}$ on the four boxes shows why the first formula cannot in general use marginal CDFs alone.
- **Independent coordinates with atoms.** Take independent bits $U,V$ with $\mathbb P(U=0)=1/3$ and $\mathbb P(V=0)=3/4$. In the order $L\times L,L\times R,R\times L,R\times R$, the box masses are $1/4,1/12,1/2,1/6$. With respective values $-2,4,1,3$, the mean is $-2/4+4/12+1/2+3/6=5/6$. In particular $0$ belongs to $L$, not $R$, while $\mathbb P(0<U\le1)=F_U(1)-F_U(0)=2/3$. The function $g(u,v)=\mathbf 1_{\{u\le1/2\}}$ instead uses two vertical strips and has mean $1/3$. Thus $(f+g)/2$ has mean $7/12$. The two function values are not independent: $f=-2$ implies $g=1$, which is not certain unconditionally.

## Depends on

- [Expected value of a random variable](../laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Law of a random element](../probability-measures/probability-measure-map.md)
- [Independence of random variables](independence/independence-sigma-fields.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Joint law of a finite independent family](joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Mass of a half-open interval via the CDF](../../distributions/distribution-functions/cumulative-distribution-function/measure-ioc-eq-of-real-cdf.md)
- [Limits of a real distribution function at infinity](../../distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)

## Expansion

The two proof obligations have different scopes: integration of a finite signed simple function needs no product law; replacing box masses by marginal increments needs the rectangle rule for a finite product of arbitrary probability measures. A source check for the latter must distinguish the endpoint and independence conventions in the cited formulas from the deductions above, in particular for atoms on a tile boundary.

## Sources

- Matteo Aldeghi, Florian Häse, Riley J. Hickman, Isaac Tamblyn and Alán Aspuru-Guzik, *Golem: an algorithm for robust experiment and process optimization*, Chemical Science 12 (2021), 14792–14807, supplementary Section S.1 A: Eqs. 13–16 (tile sum), Eqs. 17–19 (coordinate factorization), and Eq. 20 (average). DOI [10.1039/d1sc01545a](https://doi.org/10.1039/d1sc01545a), arXiv:[2103.03716v2](https://arxiv.org/abs/2103.03716v2). The extension to arbitrary Borel laws in the first formula and the treatment of atoms and unbounded endpoints are justified by the indicator and CDF arguments above.
