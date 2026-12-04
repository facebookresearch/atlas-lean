
# Effective wealth is Pareto with tail inequality equal to the net capital share

In the [task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md), let households follow the [linear saving rule](linear-saving-in-effective-wealth.md) with $0 < g = (r - \rho)/\sigma < \min\{p, r\}$, and let the time $T$ since the last dissipation shock be exponential with rate $p$. Write $\zeta = p/g = p\sigma/(r - \rho) > 1$. Then for a household of type $z$:

$$\mathbb P\bigl(x \ge x_0 \mid z\bigr) = \Bigl(\frac{x_0}{w_z/r}\Bigr)^{-\zeta} \quad (x_0 \ge w_z/r), \qquad \mathbb P(\text{wealth} \ge a \mid z) = \Bigl(\frac{a + w_z/r}{w_z/r}\Bigr)^{-\zeta} \quad (a \ge 0),$$

$$\mathbb P(\text{income} \ge y \mid z) = \Bigl(\frac{\max\{y, w_z\}}{w_z}\Bigr)^{-\zeta} \quad (y > 0),$$

where income is $w_z + r a = r x$. The unconditional distributions are the mixtures with weights $\ell_z$. In particular, effective wealth is Pareto with exponent $\zeta$, and its tail inequality $1/\zeta = (r - \rho)/(p\sigma)$ is the inverse of the exponent. At the steady state this equals the net capital share $\alpha^*_{\text{net}}$, so it increases with the capital share $\alpha$.

## Depends on

- [Linear saving in effective wealth](linear-saving-in-effective-wealth.md)
- [Automation raises the steady-state return to wealth](automation-raises-the-steady-state-return-to-wealth.md)

## Proof depends on

- [Linear saving in effective wealth](linear-saving-in-effective-wealth.md): $x_T = (w_z/r)\, e^{g T}$.
- [Automation raises the steady-state return to wealth](automation-raises-the-steady-state-return-to-wealth.md): the steady-state net capital share and its monotonicity in $\alpha$.

For $x_0 \ge w_z/r$, $x_T \ge x_0$ exactly when $T \ge g^{-1} \log(x_0 r/w_z)$, which has probability $e^{-(p/g) \log(x_0 r/w_z)} = (x_0 r/w_z)^{-\zeta}$. The wealth formula substitutes $x_0 = a + w_z/r$. For income, $r x_T \ge y$ always holds when $y \le w_z$, and for $y > w_z$ it is $x_T \ge y/r$. The tail inequality is $1/\zeta = g/p = (r - \rho)/(p\sigma)$, which at $r = r^*$ is $\alpha^*_{\text{net}}$ by [the steady-state page](automation-raises-the-steady-state-return-to-wealth.md).

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.3, Proposition 3.
