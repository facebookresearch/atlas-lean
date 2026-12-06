# Error threshold with stalling after mismatches

**Classical threshold.** In Eigen's single-peak replication model a master sequence $X$ of relative replication rate $r > 1$ is copied without error with probability $q$, the per-copy fidelity, where $\mu \in (0,1)$ is the per-site error rate and $L$ the number of informative sites; every erroneous copy is a mutant $Y$ of relative rate $1$. **The page assumes the per-copy fidelity $q = e^{-\mu L}$.** Under constant resources and conserved total density, the master sequence persists at a positive stationary density if and only if $L < L^* = (\ln r)/\mu$.

**Stalling model.** Suppose instead that a misincorporation during copying produces an incomplete strand $Z$ whose further extension is slower than extension from a matched terminus by a stalling factor $S \ge 0$ (the ratio of matched to mismatched extension rates), so that a copy containing errors is completed later than an accurate copy; mutants undergo the analogous reactions, strand separation is fast relative to chemical copying, resources are constant and $[X] + [Y] + [Z]$ is conserved. In the deterministic large-population limit the master sequence has a positive stationary density exactly when

$$L < L_S^* = \frac{\ln\bigl(r + \mu S (r-1)\bigr)}{\mu}.$$

**Properties.** In the source's words, "this limit is always greater than or equal to the original Eigen condition"; "As with the classical model, $L^*_s$ is inversely proportional to $\mu$"; and "as $S$ increases (i.e., as stalling becomes more pronounced), $L^*_s$ also increases. This effect is weighted by $\mu$ because the synthesis of new strands is stalled longer if they contain multiple mutations." (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation").

## Depends on

- [Error threshold](master-equilibrium-pos-iff.md)
- [Maximal genome length](one-lt-mul-pow-iff.md)

## Expansion

Accurate copies of the master finish quickly and start the next round of replication, while inaccurate copies wait in the stalled state, so stalling lowers the effective production rate of mutants relative to masters and acts like an increase of the master's relative fitness from $r$ to $r + \mu S(r-1)$ inside the logarithm. With nonenzymatic template-directed polymerization measured at $\mu \approx 0.076$ and $S \approx 124$, the classical bound gives $L^* \approx 13$ informative sites at $r = e$, whereas the stalling bound gives $L_S^* \approx 39$, long enough for short functional nucleic acids. A variant in which slowly completed copies are more likely to be degraded gives the same threshold.

## Remarks

**The source's version.** Rajamani et al. write that "$q$ is the probability of replicating without errors (i.e., $q = (1 - \mu)^L$, where $\mu$ is the mutation rate per base and $L$ is the number of functionally informative sites)", that in the classical model "the master sequence can survive only if $L$ is less than a critical $L^* = (\ln r)/\mu$ (Supporting Information)", and that "this equation is often approximated as $L^* \approx 1/\mu$ (corresponding to $r = e$) or roughly one error per replication" (Introduction). For the stalling model they write: "We obtained a new expression for the maximum genome information corresponding to the condition that [X] > 0 in the stationary state, namely that $L^*_s = \ln[r + \mu S(r - 1)]/\mu$ (Figure 3a)." (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation"). The source gives $L^*_S$ and its classical $L^* = (\ln r)/\mu$ without an error term; it takes $q = (1-\mu)^L$, and the statement above assumes $q = e^{-\mu L}$.

## Sources

- S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak, I. A. Chen, "Effect of stalling after mismatches on the error catastrophe in nonenzymatic nucleic acid replication", Journal of the American Chemical Society (2010), Introduction and Results ("Modified Error Threshold Including the Effect of Stalling after Mutation"), <https://doi.org/10.1021/ja100780p> (PMC2857888).
