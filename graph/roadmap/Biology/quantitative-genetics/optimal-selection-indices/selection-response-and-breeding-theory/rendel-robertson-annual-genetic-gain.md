# Rendel-Robertson rate of genetic gain per unit time

In the four-pathway breeding model (sires of sires, sires of dams, dams of sires, dams of dams), the asymptotic genetic gain per unit time is the sum of the four intensity–accuracy products times the additive standard deviation, divided by the sum of the four generation intervals.

Let a closed population with constant additive standard deviation $\sigma_A>0$ select parents along the four pathways $k\in\{SS,SD,DS,DD\}$ (sires to breed sons, sires to breed daughters, dams to breed sons, dams to breed daughters) with selection intensities $i_k\ge0$, accuracies $r_k\in[0,1]$ of the selection criteria for breeding value and generation intervals $L_k>0$ (mean parental age at the birth of the offspring); assume the scheme is constant in time, every offspring receives half of its genes from each parent, and responses add (infinitesimal model, $\sigma_A$ unchanged).

**Theorem (Rendel and Robertson, 1950).** Under the hypotheses above each pathway carries one quarter of the genes of a descendant two generations later, and the asymptotic rate of genetic gain per unit time is

$$
\Delta G=\frac{(i_{SS}r_{SS}+i_{SD}r_{SD}+i_{DS}r_{DS}+i_{DD}r_{DD})\,\sigma_A}{L_{SS}+L_{SD}+L_{DS}+L_{DD}}.
$$

The formula is specific to this four-pathway structure; schemes with other pathway structures or unequal gene contributions require the gene-flow weights of Hill's theorem.

## Depends on

None.

## Proof depends on

- [Breeder's equation](../../breeder-s-equation/response-eq.md)
- [Effective population size with overlapping generations](../../../population-genetics/effective-population-size/effective-size-with-overlapping-generations.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Selection pathways, intensities, accuracies and generation intervals.
2. Per-generation response as average of pathway superiorities.
3. Conversion to response per unit time by dividing by the mean generation interval.

## Sources

- [J. M. Rendel and A. Robertson, *Estimation of genetic gain in milk yield by selection in a closed herd of dairy cattle*, Journal of Genetics 50 (1950), 1-8](https://doi.org/10.1007/BF02986789)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
