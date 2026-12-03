# Tax rules when the transfer is not optimized

Under the hypotheses of [the modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md), except that the first-order condition
with respect to the transfer $T$ is not assumed (the transfer is fixed, possibly at a non-optimal level), suppose that $\bar\lambda^* > 0$, so that
$\mathrm{MCF} = \eta/\bar\lambda^*$ is defined and positive. Then

$$1 - \frac{1}{\mathrm{MCF}} + \frac{\xi_l}{\mathrm{MCF}} = \frac{t}{1 - t}\big(-\bar\varepsilon_{lt}\big) + \frac{\tau - \alpha\mu/(\bar\lambda^*\,\mathrm{MCF})}{1 + \tau}\big(-\overline{\gamma\varepsilon_{qt}}\big),$$

$$1 - \frac{1}{\mathrm{MCF}} + \frac{\xi_q}{\mathrm{MCF}} = \frac{t}{1 - t}\Big(-\frac{\bar\varepsilon_{l\tau}}{\bar\gamma}\Big) + \frac{\tau - \alpha\mu/(\bar\lambda^*\,\mathrm{MCF})}{1 + \tau}\Big(-\frac{\overline{\gamma\varepsilon_{q\tau}}}{\bar\gamma}\Big),$$

$$(1 - \xi_E)\,N \int \frac{u_E}{u_c}\,dF = \mathrm{MCF}\Big[\frac{\mu}{\eta} + \delta N\Big(\frac{t}{1 - t}\big(-\bar\varepsilon_{lE}\big) + \frac{\tau - \alpha\mu/(\bar\lambda^*\,\mathrm{MCF})}{1 + \tau}\big(-\overline{\gamma\varepsilon_{qE}}\big)\Big)\Big],$$

where $\alpha\mu/(\bar\lambda^*\,\mathrm{MCF}) = \alpha\mu/\eta$.

Proof: the derivatives of indirect utility and the substitutions of the Slutsky equations are those of the main page, which do not use the
condition for $T$. With $\int \lambda^*_n y_n\,dF = \bar\lambda^*\,\bar y\,(1 - \xi_y)$ for $y = z, q, m$, the condition for $t$ becomes

$$-\bar\lambda^*\bar z(1 - \xi_l) + \eta\bar z + \eta\frac{t}{1 - t}\int \varepsilon_{lt} z_n\,dF + \frac{\eta\tau - \alpha\mu}{1 + \tau}\int \gamma_n\varepsilon_{qt} z_n\,dF = 0;$$

dividing by $\eta\bar z > 0$ and using
$\bar\lambda^*/\eta = 1/\mathrm{MCF}$ gives the first rule. The condition for $\tau$, divided by $\eta\bar q > 0$ with $\bar q = \frac{1 - t}{1 + \tau}\bar\gamma\bar z$ and

$$\int \varepsilon_{q\tau} q_n\,dF = \frac{1 - t}{1 + \tau}\,\overline{\gamma\varepsilon_{q\tau}}\,\bar z,$$

gives the second. The condition for $E$, multiplied by $N/\bar\lambda^*$, with $\mu/\bar\lambda^* = \mathrm{MCF}\,\mu/\eta$,
$\eta/\bar\lambda^* = \mathrm{MCF}$ and $\bar z/E = \delta/(1 - t)$, gives the third.

## Depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)
- [The linear-tax economy with a polluting good](../linear-tax-economy-with-a-polluting-good/linear-tax-economy-with-a-polluting-good.md)

## Proof depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)

## Sources

- Bas Jacobs and Ruud A. de Mooij, "Pigou meets Mirrlees: On the irrelevance of tax distortions for the second-best Pigouvian tax", *Journal of Environmental Economics and Management* 71 (2015), 90–108, <https://doi.org/10.1016/j.jeem.2015.01.003>, section "Optimal linear taxation", Proposition 3 (second-best constrained optimum), equations (26)–(28), with its proof:
  the first-order conditions (10)–(12) without (9). $\bar\lambda^* > 0$ is stated here so that the marginal cost of public funds is defined.
