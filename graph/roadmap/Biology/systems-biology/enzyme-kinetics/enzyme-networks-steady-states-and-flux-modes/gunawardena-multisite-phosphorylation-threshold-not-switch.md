# Gunawardena theorem: distributive multisite phosphorylation gives sharp thresholds but bounded Hill-type ultrasensitivity

For sequential distributive phosphorylation of a protein with n sites, the steady-state fraction of fully phosphorylated protein has a threshold that sharpens with n, yet its effective Hill coefficient stays bounded: a good threshold but a poor switch.

Let a substrate $S$ have $n\ge1$ sites phosphorylated in a fixed order by a kinase $E$ and dephosphorylated in the reverse order by a phosphatase $F$, each step a Michaelis-Menten mechanism with enzyme-substrate intermediate, under mass-action kinetics, with positive totals of $S,E,F$. Assume all steps have the same kinetic constants, that both enzymes are scarce compared with substrate so that free enzyme amounts equal their totals, and let $\lambda>0$ be the ratio of kinase to phosphatase activity, the ratio of total enzyme amounts times the ratio of catalytic efficiencies $k_{\mathrm{cat}}/K_M$.

**Theorem (Gunawardena, 2005).** Under the hypotheses above, the steady-state phosphoform distribution is geometric with ratio $\lambda$, so the fraction of maximally phosphorylated substrate is:

$$
\frac{[S_n]}{[S_{\mathrm{tot}}]}=\frac{\lambda^{n}}{1+\lambda+\dots+\lambda^{n}}.
$$

This response has threshold value $\lambda=1$ and becomes step-like as $n\to\infty$, but its effective Hill coefficient, defined from the ratio of the inputs giving $90\%$ and $10\%$ response, remains bounded as $n\to\infty$ and tends to $2$; many sites sharpen the threshold without producing a switch of Hill coefficient $n$.

## Depends on

None.

## Proof depends on

- [Rational parameterisation of multisite modification steady states](../../../../Biology/systems-biology/chemical-reaction-network-theory/multisite-phosphorylation/rational-parameterisation-theorem-for-multisite-ptm-systems.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. $n$-site sequential distributive modification with Michaelis-Menten intermediates and the enzyme-scarce regime.
2. Steady-state distribution of phosphoforms in geometric form, via the rational parametrization of multisite steady states.
3. Threshold location and sharpening as $n$ grows.
4. Estimate of the effective Hill coefficient.

## Sources

- [J. Gunawardena, *Multisite protein phosphorylation makes a good threshold but can be a poor switch*, Proceedings of the National Academy of Sciences USA 102(41) (2005), 14617-14622.](https://doi.org/10.1073/pnas.0507322102)
