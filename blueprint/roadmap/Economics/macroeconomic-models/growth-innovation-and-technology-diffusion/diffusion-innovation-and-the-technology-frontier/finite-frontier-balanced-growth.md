# Balanced growth with a finite technology frontier

In the [diffusion and stochastic-innovation economy](diffusion-and-stochastic-innovation-economy.md):

1. if $\bar Z(0) < \infty$, then $\bar Z(t) \le \bar Z(0)e^{\gamma t} < \infty$ for all $t \ge 0$; if moreover $M(0) < \bar Z(0)$, type-$h$ firms have positive
   mass arbitrarily close to the frontier at time $0$, $\Phi_h(0, \bar Z(0)) - \Phi_h(0, \bar Z(0) - \epsilon) > 0$ for every $\epsilon > 0$, and
   there is $\delta > 0$ with $M(s)e^{-\gamma s} \le \bar Z(0) - \delta$ for all $s \in [0, t]$, then $\bar Z(t) = \bar Z(0)e^{\gamma t}$;

2. on a balanced growth path with $\bar Z(0) < \infty$, the growth rate $g$ of the adoption threshold $M(t)$ equals the growth rate of aggregate output
   $Y(t) = \mathbb{E}_t[Z]$;

3. hence, on a balanced growth path with $\bar Z(0) < \infty$, $M(0) < \bar Z(0)$ and the type-$h$ mass condition of part 1, $g = g_Y = \gamma$ and the
   normalized frontier $\bar z = \log(\bar Z(t)/M(t))$ is a finite constant.

*Proof of part 1.* No firm's productivity grows faster than $\gamma$: type-$\ell$ firms do not grow, and adopters draw from $\Phi(t, \cdot)$ and
leapfroggers jump to $\bar Z(t)$, neither above the frontier. Hence $\bar Z(t) \le \bar Z(0)e^{\gamma t}$. For the lower bound fix $\epsilon \in (0, \delta)$; then
$M(s) \le (\bar Z(0) - \delta)e^{\gamma s} < (\bar Z(0) - \epsilon)e^{\gamma s}$ for $s \in [0, t]$. A
type-$h$ firm starting in $(\bar Z(0) - \epsilon, \bar Z(0)]$ that neither switches type nor leapfrogs on $[0, t]$, which happens with probability
$e^{-(\lambda_h + \eta)t} > 0$, has productivity above $(\bar Z(0) - \epsilon)e^{\gamma s} > M(s)$ at every $s \le t$, so it never sits at the adoption threshold
and never adopts. A positive mass of such firms exists, so $\bar Z(t) \ge (\bar Z(0) - \epsilon)e^{\gamma t}$; letting $\epsilon \to 0$ gives the equality.

*Proof of part 2.* Productivities lie in $[M(t), \bar Z(t)]$ with $\bar Z(t) < \infty$, so $Z - M(t)$ is bounded and nonnegative. The layer-cake formula with
$p = 1$ applied to $Z - M(t)$ gives $\mathbb{E}_t[Z] = M(t) + \int_0^\infty \Pr_t(Z - M(t) \ge s)\,ds$; since $\Phi(t, \cdot)$ has at most countably many atoms,
$\Pr_t(Z \ge M(t) + s) = 1 - \Phi(t, M(t) + s)$ for all but countably many $s$, so $\mathbb{E}_t[Z] = M(t) + \int_{M(t)}^{\bar Z(t)}[1 - \Phi(t, Z)]\,dZ$. The change of
variables $Z = M(t)e^z$ turns the integral into $M(t)\int_0^{\bar z(t)}[1 - F(t, z)]e^z\,dz$, so

$$Y(t) = M(t)\Bigl[1 + \int_0^{\bar z(t)}[1 - F(t, z)]e^z\,dz\Bigr].$$

On a balanced growth path $F(t, \cdot) = F$ and $\bar z$ are constant, so the bracket is a positive constant and $Y'/Y = M'/M = g$.

*Proof of part 3.* By the upper bound of part 1, $M(0)e^{gt} = M(t) \le \bar Z(t) \le \bar Z(0)e^{\gamma t}$ for all $t$, so $g \le \gamma$. Then
$M(s)e^{-\gamma s} = M(0)e^{(g-\gamma)s} \le M(0) = \bar Z(0) - \delta$ with $\delta = \bar Z(0) - M(0) > 0$, so part 1 gives $\bar Z(t) = \bar Z(0)e^{\gamma t}$ and $\bar z(t) = \log(\bar Z(0)/M(0)) + (\gamma - g)t$.
Stationarity of the normalized distribution requires $\bar z$ constant, so $g = \gamma$, and $g_Y = g$ by part 2.

## Depends on

- [Diffusion and stochastic-innovation economy](diffusion-and-stochastic-innovation-economy.md)

## Proof depends on

- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- J. Benhabib, J. Perla and C. Tonetti, "Reconciling models of diffusion and innovation: a theory of the productivity distribution and technology frontier", *Econometrica* 89(5):2261–2301, 2021, <https://doi.org/10.3982/ECTA15020>, Lemma 1, Lemma 2 and Proposition 1 (Sections 2–3).
