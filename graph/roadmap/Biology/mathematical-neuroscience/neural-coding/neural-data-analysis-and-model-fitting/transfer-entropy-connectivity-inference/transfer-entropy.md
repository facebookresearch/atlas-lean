# Transfer entropy

Let $I$ and $J$ take values in finite sets $A$ and $B$. For a history length $k \ge 0$, let $p$ be any probability mass function on $A \times A^k \times B^k$. Write $a$ for the next target value and $x, y$ for the target and source histories, listed newest first; for jointly stationary processes $(I_n)$ and $(J_n)$, $p$ is the law of $\big(i_{n+1}, i^{(k)}_n, j^{(k)}_n\big)$ with $i^{(k)}_n = (i_n, i_{n-1}, \dots, i_{n-k+1})$ and similarly $j^{(k)}_n$, the same law for every $n$. Write $p(x, y)$, $p(a, x)$ and $p(x)$ for the marginals, and put $r(a \mid x, y) = p(a, x, y)/p(x, y)$ and $s(a \mid x) = p(a, x)/p(x)$, taking division by zero as zero. The **transfer entropy** from $J$ to $I$, in bits, is

$$T_{J \to I}(p) = \sum_{a, x, y} p(a, x, y) \log_2 \frac{r(a \mid x, y)}{s(a \mid x)} .$$

An atom with zero joint mass contributes zero. No stationarity assumption is made on $p$.

## Related results

- [Transfer entropy is conditional mutual information](transfer-entropy-eq-cmi.md)
- [Transfer entropy detects a direction that one-lag affine prediction misses](exists-transfer-entropy-directed-nonline.md)

## Sources

- T. Schreiber, "Measuring information transfer", Physical Review Letters 85 (2000), 461–464, <https://doi.org/10.1103/PhysRevLett.85.461> (numbering of arXiv:nlin/0001042v1: Eqs. (1) and (4)).
- O. Stetter, D. Battaglia, J. Soriano and T. Geisel, "Model-free reconstruction of excitatory neuronal connectivity from calcium imaging signals", PLoS Computational Biology 8 (2012), e1002653, Materials and Methods, [Eq. (9)](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1002653#pcbi.1002653.e191) (PMC3426566).
