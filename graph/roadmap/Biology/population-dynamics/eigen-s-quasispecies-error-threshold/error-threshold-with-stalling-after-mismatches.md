# Error threshold with stalling after mismatches

**Classical threshold.** In Eigen's single-peak replication model a master sequence $X$ of relative replication rate $r > 1$ is copied without error with probability $q$, the per-copy fidelity; every erroneous copy is a mutant $Y$ of relative rate $1$. **The page assumes the per-copy fidelity $q = e^{-\mu L}$**, where $\mu \in (0,1)$ is the per-site error rate and $L$ the number of informative sites. Under constant resources and conserved total density, the master sequence persists at a positive stationary density if and only if $L < L^* = (\ln r)/\mu$.

**Stalling model.** Suppose instead that a misincorporation during copying produces an incomplete strand $Z$ whose further extension is slower than extension from a matched terminus by a stalling factor $S \ge 0$ (the ratio of matched to mismatched extension rates), so that a copy containing errors is completed later than an accurate copy; mutants undergo the analogous reactions, strand separation is fast relative to chemical copying, resources are constant and $[X] + [Y] + [Z]$ is conserved. In the deterministic large-population limit the master sequence has a positive stationary density exactly when

$$L < L_S^* = \frac{\ln\bigl(r + \mu S (r-1)\bigr)}{\mu}.$$

**Properties.** In the source's words, "this limit is always greater than or equal to the original Eigen condition"; "As with the classical model, $L^*_s$ is inversely proportional to $\mu$"; and "as $S$ increases (i.e., as stalling becomes more pronounced), $L^*_s$ also increases. This effect is weighted by $\mu$ because the synthesis of new strands is stalled longer if they contain multiple mutations." (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation").

## Depends on

- [Error threshold](master-equilibrium-pos-iff.md)
- [Maximal genome length](one-lt-mul-pow-iff.md)

## Remarks

**The source's version.** In Rajamani et al., $q$ is the probability that replication makes no error, $q = (1 - \mu)^L$, with $\mu$ the per-base mutation rate and $L$ the number of sites carrying functional information; in the classical model the master sequence persists only for $L$ below a critical value $L^* = (\ln r)/\mu$ (Supporting Information), commonly replaced by the approximation $L^* \approx 1/\mu$ (the case $r = e$), about one error in each replication (Introduction). For the stalling model they derive a fresh formula for the largest amount of genome information, the value that corresponds to the stationary-state condition [X] > 0: $L^*_s = \ln[r + \mu S(r - 1)]/\mu$ (Figure 3a) (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation").

## Sources

- S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak, I. A. Chen, "Effect of stalling after mismatches on the error catastrophe in nonenzymatic nucleic acid replication", Journal of the American Chemical Society (2010), Introduction and Results ("Modified Error Threshold Including the Effect of Stalling after Mutation"), <https://doi.org/10.1021/ja100780p> (PMC2857888).
- Supporting Information to the article above, eqs. (3) (p. S4) and (12) (p. S7), with $a = 1/(\mu S)$ (p. S10), <https://pubs.acs.org/doi/suppl/10.1021/ja100780p>.
