# Randomly fluctuating selection

Biswas, Etheridge and Klimek (2021, Section 1, equation (1.1)) consider two alleles in an environment that switches between two states, each favouring one allele, with selection strong enough that either allele would fix quickly in a constant environment but balanced between the two states, and fluctuations fast on evolutionary time scales. Over large time scales the frequency $p$ of one allele follows

$$dp = s^2p(1 - p)(1 - 2p)\,dt + \sqrt{p(1 - p)}\,dB^1 + \sqrt2\,sp(1 - p)\,dB^2,$$

with independent Brownian motions $B^1$ for genetic drift and $B^2$ for the environmental fluctuations and a scaled selection coefficient $s$; they recover this equation as a scaling limit of a Lambda–Fleming–Viot model (their Section 3), and it coincides with the limit that Gillespie (2004) obtained from a Wright–Fisher type model. The generator is therefore $\frac12[p(1 - p) + 2s^2p^2(1 - p)^2]\partial_p^2 + s^2p(1 - p)(1 - 2p)\partial_p$: the environmental noise adds the variance $2s^2p^2(1 - p)^2$, of order $p^2$ near $0$ rather than $p$, and a drift. The drift equals the Itô–Stratonovich correction of the environmental noise term: for the noise coefficient $g(p) = \sqrt2\,sp(1 - p)$, $\frac12g(p)g'(p) = s^2p(1 - p)(1 - 2p)$ (Øksendal 2003, Section 3.3, Itô–Stratonovich conversion), so drift and environmental noise together can be written as the Stratonovich term $\sqrt2\,sp(1 - p)\circ dB^2$; this rewriting is a computation of this page, not a reading of the source. Biswas, Etheridge and Klimek (Section 2) interpret the drift biologically as marginal overdominance, a form of balancing selection: averaged over the environments a heterozygote can have higher mean fitness than either homozygote, although at any given time selection is directional. The form of the drift is thus fixed by the explicit environmental process and scaling, not by inserting a Gaussian selection term by analogy.

## Expansion

1. The [scaled jump model](scaled-two-environment-jump-model.md) specifies the balanced two-state environment, the selection and replacement scales, and the environmental refresh rate.
2. The [generator expansion](two-environment-generator-expansion.md) and [corrected-test limit](corrected-test-generator-limit.md) identify the limiting generator, with a factor of $\bar u^2$ relative to the normalized generator displayed above. The remaining step is to justify weak convergence of the frequency paths and identify their limit as the unique weak solution of the SDE with independent genetic and environmental Brownian drivers.
3. Justify the Itô–Stratonovich conversion for the environmental noise and verify that its correction equals the displayed drift.
4. Establish the boundary behaviour of the environmental variance: it vanishes to second order at both $0$ and $1$, unlike the genetic variance, which vanishes to first order there.
5. Develop the spatial scaling limit: identify the one-dimensional stochastic partial differential equation with genetic and environmental noise, and justify the higher-dimensional limits in which the genetic noise disappears but environmental noise can persist. Distinguish identification of limit points from uniqueness; general one-dimensional uniqueness is not asserted.

## Depends on

- [Scaled two-environment allele-frequency jump model](scaled-two-environment-jump-model.md)

## Proof depends on

- [Corrected-test generator limit under fluctuating selection](corrected-test-generator-limit.md)

## Sources

- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), 1–51; Sections 1, 2 and 3 and equation (1.1) in the numbering of the arXiv version, arXiv:1802.08188v2. <https://doi.org/10.1214/21-EJP593>
- B. Øksendal, *Stochastic Differential Equations: An Introduction with Applications*, 6th ed., Springer, 2003, Section 3.3, comparison of Itô and Stratonovich integrals.
