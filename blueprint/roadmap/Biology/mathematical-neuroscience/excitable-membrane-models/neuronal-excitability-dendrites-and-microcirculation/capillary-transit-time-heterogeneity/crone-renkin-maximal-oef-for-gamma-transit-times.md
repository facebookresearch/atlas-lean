# Crone–Renkin maximal OEF for gamma transit times

This page computes the maximal oxygen extraction fraction of a capillary bed in which each capillary follows Crone–Renkin kinetics and capillary transit times follow a gamma distribution. It also asks how this fraction changes with transit time heterogeneity when the mean transit time is held fixed.

Let capillary transit times in a tissue have density $h$ with mean $\mu$ and standard deviation $\sigma$ (the capillary transit time heterogeneity). Let $Q(\tau)$ be the oxygen extraction fraction of a single capillary with transit time $\tau$. The maximal oxygen extraction fraction of the bed (zero tissue oxygen tension) is

$$\mathrm{OEF}_{\max} \;=\; \int_0^\infty h(\tau)\, Q(\tau)\, d\tau .$$

In the Crone–Renkin single-capillary model, the oxygen concentration at fractional distance $x \in [0, 1]$ along a capillary is $C(x) = C(0)\, e^{-k\tau x}$. Here $k$ is the rate constant of oxygen exchange across the capillary membrane, and $Q(\tau) = 1 - C(1)/C(0)$. The gamma density with shape $\alpha > 0$ and scale $\beta > 0$ is $h(\tau) = \tau^{\alpha - 1} e^{-\tau/\beta} / (\Gamma(\alpha)\, \beta^{\alpha})$ for $\tau > 0$, where $\Gamma$ is the gamma function.

**Theorem.** Under the Crone–Renkin single-capillary model, $Q(\tau) = 1 - e^{-k\tau}$ with rate constant $k > 0$, and gamma-distributed transit times with shape $\alpha$ and scale $\beta$ (so $\mu = \alpha\beta$ and $\sigma^2 = \alpha\beta^2$), $\mathrm{OEF}_{\max} = 1 - (1 + k\beta)^{-\alpha} = 1 - \bigl(1 + k\sigma^2/\mu\bigr)^{-\mu^2/\sigma^2}$. For fixed $\mu$, $\mathrm{OEF}_{\max}$ is strictly decreasing in $\sigma > 0$ and tends to $1 - e^{-k\mu}$ as $\sigma \to 0$.

## Depends on

- [Renkin–Crone extraction with plasma protein binding](../../../../pharmacokinetics/blood-brain-barrier-transport-kinetics/renkin-crone-extraction-with-plasma-protein-binding.md)

## Proof depends on

- [Moment generating function of the gamma distribution](../../../../../Probability/distributions/continuous/gamma-distribution/gamma-mgf/mgf-gamma-measure-of-lt.md)

## Expansion

The closed form uses the gamma Laplace transform $\int h(\tau)e^{-k\tau}d\tau = (1 + k\beta)^{-\alpha}$, with $\alpha = \mu^2/\sigma^2$ and $\beta = \sigma^2/\mu$. For the dependence on $\sigma$, put $x = k\mu > 0$, so that $(1 + k\beta)^{-\alpha} = (1 + x/\alpha)^{-\alpha}$. The function $\alpha \mapsto (1 + x/\alpha)^{\alpha}$ is strictly increasing with limit $e^x$, and $\alpha$ decreases as $\sigma$ increases.

The full model replaces Crone–Renkin by a steady-state capillary equation that includes haemoglobin binding and nonzero tissue oxygen tension. $Q$ then still depends only on $k\tau$, and $k = 118\ \mathrm{s}^{-1}$ was calibrated to a resting $\mathrm{OEF}_{\max}$ of $0.3$ in rat cortex. The predicted extraction varies greatly at fixed blood flow and volume, depending on $\sigma$. This makes capillary flow homogenization a mechanism for raising oxygen extraction during activation without additional flow.

## Sources

- S. N. Jespersen, L. Østergaard, "The roles of cerebral blood flow, capillary transit time heterogeneity, and oxygen tension in brain oxygenation and metabolism", *Journal of Cerebral Blood Flow & Metabolism* 32(2) (2012) 264–277, Materials and methods, "Modeling Oxygen Extraction Capacity as a Function of Tissue Oxygen Tension and Capillary Transit Time Characteristics in Steady State", and Results, "Combined effect of capillary transit time heterogeneity and vasodilation on maximum oxygen extraction fraction" (Figure 4A), <https://doi.org/10.1038/jcbfm.2011.153> (PMC3272609).
