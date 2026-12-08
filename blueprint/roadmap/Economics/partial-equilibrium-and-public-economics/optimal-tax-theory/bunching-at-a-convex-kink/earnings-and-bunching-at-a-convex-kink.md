# Earnings and bunching at a convex kink

In [earnings choice with isoelastic quasilinear utility](earnings-choice-with-isoelastic-quasilinear-utility.md):

1. under a linear tax $t$, the unique optimal earnings are $z = n(1 - t)^e$;
2. under the convex kink at $z^*$, the unique optimal earnings are $z = n(1 - t_0)^e$ if $n \le z^*/(1 - t_0)^e$, $z = z^*$ if
   $z^*/(1 - t_0)^e \le n \le z^*/(1 - t_1)^e$, and $z = n(1 - t_1)^e$ if $n \ge z^*/(1 - t_1)^e$;
3. the fraction of agents who choose exactly $z^*$ under the kink but would not under the linear tax $t_0$ is

    $$B = F\big(z^*/(1 - t_1)^e\big) - F\big(z^*/(1 - t_0)^e\big) = H_0(z^* + \Delta z^*) - H_0(z^*),$$

    where $\Delta z^*/z^* = \rho - 1$; that is, exactly the agents whose earnings under
    the linear tax lie in $(z^*, z^* + \Delta z^*]$ bunch at the kink;

4. if $F$ has a density $f$ continuous on $(0, \infty)$, the density $h$ of earnings under the kink satisfies $h(z) = h_0(z)$ for $z < z^*$ and
   $h(z) = \rho\,h_0(\rho z)$ for $z > z^*$, so its one-sided limits at $z^*$ are $h(z^*)_- = h_0(z^*)$ and $h(z^*)_+ = \rho\,h_0(\rho z^*)$.

## Proof

Let $\varphi_n(z) = \frac{n}{1 + 1/e}(z/n)^{1 + 1/e}$, which is continuous on $[0, \infty)$, differentiable on $(0, \infty)$ with $\varphi_n'(z) = (z/n)^{1/e}$, strictly
increasing and strictly convex, with $\varphi_n'(z) \to 0$ as $z \to 0$ and $\varphi_n'(z) \to \infty$ as $z \to \infty$.

*1.* $g(z) = (1 - t)z - \varphi_n(z)$ is strictly concave with $g'(z) = 1 - t - (z/n)^{1/e}$, positive below and negative above $z = n(1 - t)^e$, so this is the unique
maximizer.

*2.* $g(z) = C(z) - \varphi_n(z)$ is continuous and strictly concave, since $C$ is concave (slopes $1 - t_0 > 1 - t_1$) and $\varphi_n$ strictly convex; its right
and left derivatives are $1 - t_0 - \varphi_n'(z)$ below $z^*$ and $1 - t_1 - \varphi_n'(z)$ above. If $n(1 - t_0)^e \le z^*$, $g' > 0$ on $(0, n(1 - t_0)^e)$ and $g' < 0$ on
$(n(1 - t_0)^e, z^*)$ and, as $1 - t_1 < 1 - t_0$, also above $z^*$; so $n(1 - t_0)^e$ is the maximizer. If $n(1 - t_1)^e \ge z^*$, symmetrically $n(1 - t_1)^e$ is. Otherwise
$\varphi_n'(z^*) \in (1 - t_1, 1 - t_0)$, so $g$ increases below $z^*$ and decreases above: $z^*$ is the maximizer. The three conditions on $n$ are those stated,
since $n(1 - t)^e \le z^* \iff n \le z^*/(1 - t)^e$; at the boundary values the formulas agree.

*3.* By 2 and 1, an agent chooses $z^*$ under the kink and not under $t_0$ exactly when $z^*/(1 - t_0)^e < n \le z^*/(1 - t_1)^e$, a set of probability
$F(z^*/(1 - t_1)^e) - F(z^*/(1 - t_0)^e)$; and $H_0(z^* + \Delta z^*) = F(z^*\rho/(1 - t_0)^e) = F(z^*/(1 - t_1)^e)$.

*4.* For $z < z^*$, by 2 earnings are at most $z$ exactly when $n \le z/(1 - t_0)^e$, so the distribution of earnings is $H_0$ there; for $z > z^*$ it is
$F(z/(1 - t_1)^e) = H_0(\rho z)$. Differentiating, with $f$ continuous, gives $h_0(z)$ and $\rho\,h_0(\rho z)$, and the one-sided limits follow from the continuity of
$h_0$.

## Depends on

- [Earnings choice with isoelastic quasilinear utility](earnings-choice-with-isoelastic-quasilinear-utility.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- Emmanuel Saez, "Do Taxpayers Bunch at Kink Points?", *American Economic Journal: Economic Policy* 2(3) (2010), 180–212, <https://doi.org/10.1257/pol.2.3.180>, Section I.B, equation (2), the earnings densities under the kink, the bunching interval of abilities and equation (3).
  The bunching formulas (4)–(5), which use the trapezoid approximation

    $$\int_{z^*}^{z^* + \Delta z^*} h_0 \approx \Delta z^*\,(h_0(z^*) + h_0(z^* + \Delta z^*))/2,$$

    are not stated here;
    part 3 is the exact identity they approximate.
    Version read: the published article (header "American Economic Journal: Economic Policy 2 (August 2010): 180–212", with the DOI).
