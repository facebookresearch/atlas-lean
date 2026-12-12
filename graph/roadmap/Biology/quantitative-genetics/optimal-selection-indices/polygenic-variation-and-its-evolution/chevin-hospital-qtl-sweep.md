# Chevin-Hospital selective sweep at a QTL in a polygenic background

In the reduced Chevin–Hospital dynamics of a major QTL and an infinitesimal background responding to an optimum shift, the background closes the gap and the QTL allele's log-odds can rise by at most its effect times the initial displacement over the background variance.

Let a trait have mean $\bar z=\bar z_B+2ap$, where $\bar z_B$ is the mean of an infinitesimal background with constant additive variance $V_B>0$ and $p$ the frequency of an allele of effect $a\ne0$ per copy at a biallelic QTL; in continuous time, to first order in weak Gaussian stabilizing selection of strength $V_s>0$ toward an optimum shifted to $\theta$ at time $0$, let $D(t)=\theta-\bar z(t)$, $\dot{\bar z}_B=V_BD/V_s$ and $\dot p=a\,p(1-p)D/V_s$ (neglecting the $O(a^2)$ stabilizing term), with $p(0)\in(0,1)$ and $aD(0)>0$.

**Theorem (reduced dynamics of Chevin and Hospital, 2008).** Under the hypotheses above $D(t)\to0$ without changing sign and the QTL frequency converges to a limit $p_\infty<1$ with

$$
\operatorname{logit}p_\infty-\operatorname{logit}p(0)=\frac{a}{V_s}\int_0^\infty D(t)\,dt\le\frac{a\,D(0)}{V_B}.
$$

Proof: $\dot D=-(V_B+2a^2p(1-p))D/V_s$, so $D$ keeps its sign and $\int_0^\infty|D|\,dt\le V_s|D(0)|/V_B$, while $\tfrac{d}{dt}\operatorname{logit}p=aD/V_s$. This bound concerns the reduced model only; in the full model, which keeps the $O(a^2)$ stabilizing term and can fix the allele for some parameters, the source studies fixation separately.

## Depends on

None.

## Proof depends on

- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)
- [Breeder's equation](../../breeder-s-equation/response-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Coupled major-locus and infinitesimal background model.
2. Time-dependent selection coefficient on the QTL.
3. Trajectory analysis and fixation versus stalling.

## Sources

- [L.-M. Chevin and F. Hospital, *Selective sweep at a quantitative trait locus in the presence of background genetic variation*, Genetics 180 (2008), 1645-1660](https://doi.org/10.1534/genetics.108.093351)
