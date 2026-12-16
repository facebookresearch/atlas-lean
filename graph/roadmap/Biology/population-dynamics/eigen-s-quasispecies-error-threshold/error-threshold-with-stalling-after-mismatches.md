# Error threshold with stalling after mismatches

**Classical threshold.** In Eigen's single-peak replication model a master sequence $X$ of relative replication rate $r > 1$ is copied without error with probability $q$, the per-copy fidelity; every erroneous copy is a mutant $Y$ of relative rate $1$. **The page assumes the per-copy fidelity $q = e^{-\mu L}$**, where $\mu \in (0,1)$ is the per-site error rate and $L$ the number of informative sites. Under constant resources and conserved total density, the master sequence persists at a positive stationary density if and only if $L < L^* = (\ln r)/\mu$.

**Stalling model.** Suppose instead that every erroneous copy, of a master or of a mutant template, is first an incomplete strand $Z$ that has stalled after the mismatch. Strands separate before stalled copies are finished, and a stalled strand that re-anneals to a master or mutant template is completed into a mutant at rate $a > 0$. One unit chosen at random is removed for each unit made, so that in the large-population limit the frequencies $x$, $y$, $z$ of $X$, $Y$, $Z$ stay on the simplex $x + y + z = 1$ and evolve by

$$\begin{aligned} \dot x &= rqx - \Phi x, \\ \dot y &= qy + axz + ayz - \Phi y, \\ \dot z &= r(1-q)x - axz + (1-q)y - ayz - \Phi z, \end{aligned} \qquad \Phi = rx + y.$$

Let $S > 0$ measure the additional delay per mismatch in units of the baseline copying time per base. In the source's near-threshold estimate for mutant templates, the baseline time is $1/L$ per base, so the mean of $\mu L$ mismatches gives an extra time of $\mu S$ and a completion rate $a = 1/(\mu S)$ (Supporting Information, p. S10). With the fidelity $q$ assumed above, these equations have a [stationary state with $x > 0$](has-positive-master-state.md) exactly when

$$q > \frac{a}{r(a+1) - 1}.$$

With the completion rate $a = 1/(\mu S)$ the critical fidelity is $1/\bigl(r + \mu S(r-1)\bigr)$, so, with $q = e^{-\mu L}$, the condition reads $L < L_S^*$, where

$$L_S^* = \frac{\ln\bigl(r + \mu S (r-1)\bigr)}{\mu}$$

is the error threshold of the stalling model, the source's length bound. The no-stalling limit of this model is $S \downarrow 0$, or $a \to \infty$ (Supporting Information, p. S6). In that limit $L_S^*$ reduces to the classical threshold $L^*$.

**Properties.** The source observes that $L_S^*$ is never below Eigen's bound $L^*$; that, as in the classical model, $L_S^*$ is inversely proportional to $\mu$; and that $L_S^*$ grows with $S$, more strongly when $\mu$ is larger, since a new strand with several mismatches stalls for longer (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation").

## Depends on

- [Error threshold](master-equilibrium-pos-iff.md)
- [Maximal genome length](one-lt-mul-pow-iff.md)
- [Positive-master stationary state of the stalling equations](has-positive-master-state.md)

## Remarks

**The source's version.** In Rajamani et al., $q$ is the probability that replication makes no error, $q = (1 - \mu)^L$, with $\mu$ the per-base mutation rate and $L$ the number of sites carrying functional information; in the classical model the master sequence persists only for $L$ below a critical value $L^* = (\ln r)/\mu$ (Supporting Information), commonly replaced by the approximation $L^* \approx 1/\mu$ (the case $r = e$), about one error in each replication (Introduction). For the stalling model they derive a fresh formula for the largest amount of genome information, the value that corresponds to the stationary-state condition [X] > 0: $L^*_s = \ln[r + \mu S(r - 1)]/\mu$ (Figure 3a) (Results, "Modified Error Threshold Including the Effect of Stalling after Mutation"). Their Introduction and their Materials and Methods ("Calculation of Mutation Rate and Stalling Factor") define the stalling factor as the ratio of the extension rate from a matched terminus to that from a mismatched one.

## Sources

- S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak, I. A. Chen, "Effect of stalling after mismatches on the error catastrophe in nonenzymatic nucleic acid replication", Journal of the American Chemical Society (2010), Introduction, Materials and Methods ("Calculation of Mutation Rate and Stalling Factor") and Results ("Modified Error Threshold Including the Effect of Stalling after Mutation"), <https://doi.org/10.1021/ja100780p> (PMC2857888).
- Supporting Information to the article above, eq. (3) (p. S4), eq. (4) (p. S5), reactions (8) and equations (9) (p. S6), eq. (12) (p. S7), and the copying times that give $a = 1/(\mu S)$ (p. S10), <https://pubs.acs.org/doi/suppl/10.1021/ja100780p>.
- The critical fidelity above holds exactly, for $r > 1$, $a > 0$ and $0 < q \le 1$: it is the second clause of `Domains.Biology.Dynamics.QuasispeciesStalling.errorThreshold_stalling`, whose proof is checked in this repository; the source derives it to leading order in $x$ (Supporting Information, p. S7).
