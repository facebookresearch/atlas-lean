# Derivative of an integral with a moving lower limit

Let $E$ be a normed space over $\mathbb{R}$, $U \subseteq E$ open, $\theta_0 \in U$, and $a \colon U \to \mathbb{R}$ Fréchet differentiable at $\theta_0$, with
$a_0 = a(\theta_0)$. Let $\varphi \colon U \times \mathbb{R} \to \mathbb{R}$, $c < a_0$, $V \subseteq U$ a neighborhood of $\theta_0$, and $h \colon (c, \infty) \to \mathbb{R}$
integrable. Suppose that

1. for every $\theta \in V$, $\varphi(\theta, \cdot)$ is almost everywhere strongly measurable and integrable on $(c, \infty)$;
2. for almost every $t > c$ and every $\theta \in V$, $\theta \mapsto \varphi(\theta, t)$ has a Fréchet derivative $D_\theta \varphi(\theta, t)$ at $\theta$ with
   $\|D_\theta \varphi(\theta, t)\| \le h(t)$, and $D_\theta \varphi(\theta_0, \cdot)$ is almost everywhere strongly measurable on $(c, \infty)$;
3. $\varphi$ is continuous at $(\theta_0, a_0)$.

Then $\Phi(\theta) = \int_{(a(\theta), \infty)} \varphi(\theta, t)\,dt$, defined for $\theta$ near $\theta_0$, has Fréchet derivative
$D\Phi(\theta_0) = \int_{(a_0, \infty)} D_\theta \varphi(\theta_0, t)\,dt - \varphi(\theta_0, a_0)\,Da(\theta_0)$ at $\theta_0$.

## Proof

Since $a$ is continuous at $\theta_0$, $a(\theta) > c$ for $\theta$ near $\theta_0$. By [splitting over a half-line](splitting-an-integral-over-a-half-line.md)
and [additivity](additivity-of-the-interval-integral.md),
$\Phi(\theta) = A(\theta) - B(\theta) - M(\theta)$ with $A(\theta) = \int_{(c, \infty)} \varphi(\theta, t)\,dt$, $B(\theta) = \int_c^{a_0} \varphi(\theta, t)\,dt$ and
$M(\theta) = \int_{a_0}^{a(\theta)} \varphi(\theta, t)\,dt$. [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), applied with
Lebesgue measure restricted to $(c, \infty)$ and to $(c, a_0]$ and the bound $h$, gives $DA(\theta_0) = \int_{(c, \infty)} D_\theta \varphi(\theta_0, t)\,dt$ and
$DB(\theta_0) = \int_c^{a_0} D_\theta \varphi(\theta_0, t)\,dt$. For $M$, let $\varepsilon > 0$. By hypothesis 3 there is $\delta > 0$ with
$|\varphi(\theta, t) - \varphi(\theta_0, a_0)| \le \varepsilon$ when $\|\theta - \theta_0\| < \delta$ and $|t - a_0| < \delta$, and by continuity of $a$ at $\theta_0$,
$|a(\theta) - a_0| < \delta$ for $\theta$ near $\theta_0$. For such $\theta$, the [bound by length](bound-on-an-interval-integral-by-length.md) gives
$|M(\theta) - \varphi(\theta_0, a_0)(a(\theta) - a_0)| \le \varepsilon\,|a(\theta) - a_0|$. Since $a(\theta) - a_0 = Da(\theta_0)(\theta - \theta_0) + o(\|\theta - \theta_0\|)$, so that
$|a(\theta) - a_0| = O(\|\theta - \theta_0\|)$, it follows that $M(\theta) = \varphi(\theta_0, a_0)\,Da(\theta_0)(\theta - \theta_0) + o(\|\theta - \theta_0\|)$, so
$DM(\theta_0) = \varphi(\theta_0, a_0)\,Da(\theta_0)$. Subtracting, and splitting $\int_{(c, \infty)} D_\theta \varphi(\theta_0, t)\,dt$ at $a_0$ in the same way,
$D\Phi(\theta_0) = \int_{(a_0, \infty)} D_\theta \varphi(\theta_0, t)\,dt - \varphi(\theta_0, a_0)\,Da(\theta_0)$.

## Depends on

None: the statement uses only Fréchet derivatives and Lebesgue integrals.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Splitting an integral over a half-line](splitting-an-integral-over-a-half-line.md)
- [Additivity of the interval integral](additivity-of-the-interval-integral.md)
- [Bound on an interval integral by length](bound-on-an-interval-integral-by-length.md)

## Sources

- The statement is derived on this page from the three linked results; it is the form of Leibniz's rule used, for example, for welfare and
  trade integrals with an endogenous cutoff, such as the zero-profit cutoffs in Arkolakis, Costinot and Rodríguez-Clare, "New Trade Models,
  Same Old Gains?", *American Economic Review* 102(1) (2012), 94–130, Appendix A.
