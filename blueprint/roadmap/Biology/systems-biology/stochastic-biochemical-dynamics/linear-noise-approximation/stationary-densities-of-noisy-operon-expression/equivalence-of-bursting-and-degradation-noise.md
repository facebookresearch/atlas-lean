# Equivalence of bursting and degradation noise

The slow effector of an operon can fluctuate because it is produced in random bursts or because its degradation is noisy. This page asks whether the two noise sources, each acting alone, can be told apart from the stationary density of the effector level across a population of cells.

**Setting.** In a population of cells, let $x \ge 0$ be the (dimensionless) level of the slow effector of an operon, degraded at rate $\gamma$, with regulation function $f(x) = \dfrac{1 + x^n}{K + x^n}$ for an inducible operon ($K > 1$, Hill coefficient $n$; a repressible operon uses a decreasing $f$). Below, $\int^x$ denotes an indefinite integral and $\mathcal{C}$ a normalizing constant.
- *Bursting:* production occurs in bursts at rate $\gamma\kappa_b f(x)$ with exponentially distributed amplitudes of mean $b$. The stationary density of $x$ is $u_*(x) = \dfrac{\mathcal{C}}{x}\,e^{-x/b}\exp\Big[\kappa_b\int^x \dfrac{f(y)}{y}\,dy\Big]$.
- *Degradation noise:* $dx = \gamma\big[\kappa_d f(x) - x\big]dt + \sigma\sqrt{x}\,dw$ (Itô), with $w$ a standard Brownian motion and a reflecting boundary at $0$. The stationary density of $x$ is $u_*(x) = \dfrac{\mathcal{C}}{x}\,e^{-2\gamma x/\sigma^2}\exp\Big[\kappa_e\int^x \dfrac{f(y)}{y}\,dy\Big]$ with $\kappa_e = \dfrac{2\gamma\kappa_d}{\sigma^2}$.

Here $b \leftrightarrow \sigma^2/(2\gamma)$ means exchanging $b$ with $\sigma^2/(2\gamma)$, and a bimodality region is the set of parameters for which the stationary density has two modes.

**Proposition.** Comparing these densities, the two noise sources give identical stationary densities under $b \leftrightarrow \sigma^2/(2\gamma)$ and $\kappa_b \leftrightarrow \kappa_e$: bursting and degradation noise cannot be distinguished from stationary distributions when each acts alone, and their bimodality regions coincide.

## Proof sketch

In both cases the density is a Gamma-like factor times $\exp(\kappa\int f/y)$; the exponential tail rate is $1/b$ for bursts and $2\gamma/\sigma^2$ for degradation noise, which is why the two models are interchangeable at the level of distributions.

## Sources

- Michael C. Mackey, Marta Tyran-Kamińska and Romain Yvinec, "Molecular distributions in gene regulatory dynamics", *Journal of Theoretical Biology* 274 (2011), 84–96, <https://doi.org/10.1016/j.jtbi.2011.01.020>. Preprint version: arXiv:1009.5810 (2010), Abstract, Section 5 (remark comparing the bimodality regions) and Discussion, <https://doi.org/10.48550/arXiv.1009.5810>.
