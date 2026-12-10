# Concave extraction bound on maximal OEF

This page concerns a capillary bed whose capillaries have different transit times. It asks how the maximal oxygen extraction fraction of the bed compares with the extraction of one capillary whose transit time is the mean transit time, when single-capillary extraction is a concave function of transit time.

Let $Q : [0, \infty) \to [0, 1]$ be the oxygen extraction fraction of a single capillary as a function of its transit time $\tau$. Let capillary transit times in a tissue have a probability distribution $h$ on $[0, \infty)$ with finite mean $\mu$ and standard deviation $\sigma$ (the capillary transit time heterogeneity). The maximal oxygen extraction fraction of the bed (zero tissue oxygen tension) is

$$\mathrm{OEF}_{\max} \;=\; \int_{[0,\infty)} Q(\tau)\, h(d\tau) .$$

When $h$ has a density, this is $\int_0^\infty h(\tau)\, Q(\tau)\, d\tau$. The case $\sigma = 0$, in which all transit times equal $\mu$, is the point mass $h = \delta_\mu$ at $\mu$.

**Theorem.** If $Q$ is concave, then $\mathrm{OEF}_{\max} \le Q(\mu)$, with equality when all transit times equal $\mu$ ($\sigma = 0$).

## Depends on

None.

## Proof depends on

None.

## Expansion

This is Jensen's inequality, $\mathbb{E}\,Q(\tau) \le Q(\mathbb{E}\tau)$ for concave $Q$: splitting flow between fast and slow paths loses more extraction on the fast path than it gains on the slow one.

## Sources

- S. N. Jespersen, L. Østergaard, "The roles of cerebral blood flow, capillary transit time heterogeneity, and oxygen tension in brain oxygenation and metabolism", *Journal of Cerebral Blood Flow & Metabolism* 32(2) (2012) 264–277, Results, "Nonnegligible capillary transit time heterogeneity reduces maximum oxygen extraction fraction relative to single transit time kinetics" (Figure 2A), <https://doi.org/10.1038/jcbfm.2011.153> (PMC3272609).
