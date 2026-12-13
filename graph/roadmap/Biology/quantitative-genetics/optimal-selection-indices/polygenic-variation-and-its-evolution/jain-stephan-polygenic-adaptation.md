# Jain-Stephan rapid adaptation of a polygenic trait after an optimum shift

After a sudden shift of the optimum, the signed distance of a polygenic trait's mean from the new optimum decays exponentially at the rate set by the standing genetic variance for as long as the genetic variance stays close to its initial value.

Let an additive trait have mean dynamics $\dot{\bar z}=V_G(t)(\theta'-\bar z)/V_s$ in continuous time measured in generations, with $V_s>0$ (including environmental variance) and continuous genetic variance $V_G(t)\ge0$, let the optimum shift at time $0$ to $\theta'$ with $\Delta=\theta'-\bar z(0)\ne0$, and let $c(t)=\theta'-\bar z(t)$.

**Theorem (Jain and Stephan, 2017).** Under the hypotheses above $c(t)=\Delta\exp\bigl(-\int_0^tV_G(u)\,du/V_s\bigr)$, so on any time interval with $\int_0^t|V_G(u)-V_G(0)|\,du/V_s\to0$,

$$
c(t)=\Delta\,e^{-V_G(0)\,t/V_s}\bigl(1+o(1)\bigr).
$$

Jain and Stephan show that in the short-term phase for loci of small effect the genetic variance stays at its initial value to leading order, so the mean approaches the new optimum at rate $V_G(0)/V_s$; statements about individual allele frequencies require their full multilocus model and are not part of this page.

## Depends on

None.

## Proof depends on

- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)
- [Breeder's equation](../../breeder-s-equation/response-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equilibrium allele-frequency distribution before the shift.
2. Short-term phase: mean dynamics driven by genetic variance.
3. Long-term phase and the sweep threshold for large-effect loci.

## Sources

- [K. Jain and W. Stephan, *Rapid adaptation of a polygenic trait after a sudden environmental shift*, Genetics 206 (2017), 389-406](https://doi.org/10.1534/genetics.116.196972)
