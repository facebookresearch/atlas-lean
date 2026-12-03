# Bunching at a small kink

In [earnings choice with isoelastic quasilinear utility](earnings-choice-with-isoelastic-quasilinear-utility.md), fix $t_0 < 1$ and $z^* > 0$, suppose $F$ has a density $f$ continuous on
$(0, \infty)$, and for $t_1 \in [t_0, 1)$ let $B(t_1)$ be the fraction of agents who bunch at $z^*$ under the convex kink with rates $t_0$ and $t_1$ but not under
the linear tax $t_0$. Then $B(t_0) = 0$, and $B$ has right derivative at $t_0$

$$B'(t_0) = h_0(z^*)\,z^*\,\frac{e}{1 - t_0}:$$

for a small increase $dt$ of the rate above $z^*$, the fraction bunching is $h_0(z^*)\,dz^*$ to first order, where $dz^*/z^* = e\,dt/(1 - t_0)$.

## Proof

By part 3 of [earnings and bunching at a convex kink](earnings-and-bunching-at-a-convex-kink.md), $B(t_1) = H_0(z^*\rho(t_1)) - H_0(z^*)$ with $\rho(t_1) = \big((1 - t_0)/(1 - t_1)\big)^e$ for $t_1 > t_0$, and
the same formula gives $B(t_0) = 0$ since $\rho(t_0) = 1$. The map $t_1 \mapsto (1 - t_0)/(1 - t_1)$ is positive near $t_0$ with derivative $(1 - t_0)/(1 - t_1)^2$, so by the
[derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md) and the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), $\rho$ has derivative
$e/(1 - t_0)$ at $t_0$. For $x > 0$, $F(x) = \int_0^x f(y)\,dy$ with $f$ integrable on $(0, x]$, measurable, and continuous at $x_0 = z^*/(1 - t_0)^e > 0$, so
[the derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) gives $F'(x_0) = f(x_0)$; with the chain rule,
$H_0(z) = F(z/(1 - t_0)^e)$ has derivative $f(x_0)/(1 - t_0)^e = h_0(z^*)$ at $z^*$. By the chain rule again,
$t_1 \mapsto H_0(z^*\rho(t_1))$ has derivative $h_0(z^*)\,z^*\,e/(1 - t_0)$ at $t_0$, which is the right derivative of $B$.

## Depends on

- [Earnings and bunching at a convex kink](earnings-and-bunching-at-a-convex-kink.md)

## Proof depends on

- [Earnings and bunching at a convex kink](earnings-and-bunching-at-a-convex-kink.md)
- [Derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

- Emmanuel Saez, "Do Taxpayers Bunch at Kink Points?", *American Economic Journal: Economic Policy* 2(3) (2010), 180–212, <https://doi.org/10.1257/pol.2.3.180>, Section I.A, equation (1) and the statement that the number bunching is $h(z^*)\,dz^*$. The source derives the small-kink result for
  general preferences with compensated elasticity $e$; this page states it as an exact derivative within the isoelastic quasilinear model of
  Section I.B.
  Version read: the published article (header "American Economic Journal: Economic Policy 2 (August 2010): 180–212", with the DOI).
