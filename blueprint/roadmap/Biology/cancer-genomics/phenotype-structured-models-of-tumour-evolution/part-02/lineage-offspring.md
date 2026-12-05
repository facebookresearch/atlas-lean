# Offspring law of a tumour cell lineage

For a cycle-length law $\mu$ and a death rate
$m$, the binary offspring law `binaryOffspring` with survival probability
$p = \mathcal L\mu(m)$: the measure $(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$
on $\mathbb N$ (coefficients through `ENNReal.ofReal`). A cell dies before dividing, leaving $0$
offspring, or survives its cycle and leaves $2$. For $m \ge 0$ and a probability law $\mu$ with
$\mu((-\infty, 0]) = 0$ it is a probability law (`isProbabilityMeasure_lineageOffspring`).

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 ($p_0 = 1 - e^{-m\tau}$, $p_2 = e^{-m\tau}$, averaged over $\tau$ as in Eq. (3.2)), <https://arxiv.org/abs/2003.09342>.
