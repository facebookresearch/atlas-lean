# For a finite measure on a compact real interval and a bounded measurable weight, the integrals of the weight against $(t-z)^{-k}$ are holomorphic off the interval

Let $a\le b$ be real, let $\mu$ be a finite positive Borel measure on $\mathbb R$ with $\mu(\mathbb R\setminus[a,b])=0$, and let $g:\mathbb R\to\mathbb C$ be Borel measurable and bounded on $[a,b]$. For an integer $k\ge1$ and $z\in\mathbb C\setminus[a,b]$ put

$$
G_k(z)=\int\frac{g(t)}{(t-z)^k}\,d\mu(t).
$$

**Lemma.** Each $G_k$ is defined and complex differentiable on the open set $\mathbb C\setminus[a,b]$, with $G_k'=k\,G_{k+1}$. Consequently $G_1$ has complex derivatives of all orders there, $G_1^{(n)}=n!\,G_{n+1}$ for $n\ge0$.

The integrand is taken to be $0$ for $t\notin[a,b]$; this makes it a Borel function of $t$ and changes no integral, since $\mu(\mathbb R\setminus[a,b])=0$. With $g=1$, $G_1$ is the Cauchy transform $z\mapsto\int(t-z)^{-1}\,d\mu(t)$ of $\mu$. The zero measure gives $G_k=0$.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), with the constant dominating function $k\sup_{[a,b]}|g|\,(2/\delta)^{k+1}$ on the disc of radius $\delta/2$ about $z_0$, where $\delta>0$ is the distance from $z_0$ to $[a,b]$.
- [Derivative of an integer power over a normed field](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md) and [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for the derivative $k\,g(t)(t-z)^{-k-1}$ of $z\mapsto g(t)(t-z)^{-k}$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md) and [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): $[a,b]$ is compact, so $t\mapsto|t-z_0|$ attains a minimum $\delta$ on it, and $\delta>0$ because $z_0\notin[a,b]$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
