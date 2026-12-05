# Mean count of an equilibrium renewal process

Let the inter-event intervals be independent positive random variables with a common probability density $f$, distribution function $F$ and finite mean $\mu$. In the equilibrium (stationary) version of the [renewal process](../../../../Probability/point-processes/renewal-processes/renewal-processes.md), observation starts at time $0$, the waiting time to the first event has density $(1-F(x))/\mu$ on $(0,\infty)$, and the later intervals have density $f$, all independent. Let $N_T$ be the number of events in $(0,T]$. Then

$$\mathbb{E}(N_T) = \frac{T}{\mu}\qquad\text{for every } T \ge 0.$$

The identity is exact at every window length, not only as $T\to\infty$. It depends on the equilibrium start: in the ordinary renewal process the waiting time to the first event has the density $f$ of every later interval, not $(1-F)/\mu$.

## Depends on

- [Renewal processes](../../../../Probability/point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [Renewal processes](../../../../Probability/point-processes/renewal-processes/renewal-processes.md), for the event times as sums of independent intervals.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md), to identify the mean count from its transform.

## Expansion

For $s>0$ put $\hat f(s)=\int_0^\infty e^{-sx}f(x)\,dx$, which is less than $1$ because the intervals are positive. The waiting time to the first event has transform $\hat f_1(s)=\frac1\mu\int_0^\infty e^{-sx}(1-F(x))\,dx=(1-\hat f(s))/(\mu s)$. The $r$th event time $S_r$ is that waiting time plus $r-1$ independent intervals, so $\mathbb E\,e^{-sS_r}=\hat f_1(s)\hat f(s)^{r-1}$. Let $M(T)=\mathbb E(N_T)$, with mean measure $dM$ on $[0,\infty)$. Since $N_T=\sum_{r\ge1}\mathbf 1\{S_r\le T\}$, Tonelli's theorem gives

$$\int_{[0,\infty)}e^{-st}\,dM(t)=\sum_{r\ge1}\hat f_1(s)\hat f(s)^{r-1}=\frac1{\mu s}=\int_0^\infty e^{-st}\,\frac{dt}{\mu}.$$

At $s=k+1$ for $k=0,1,2,\dots$, the finite measures $e^{-t}\,dM(t)$ and $e^{-t}\,dt/\mu$ on $[0,\infty)$ have equal transforms at every nonnegative integer $k$, so they are equal. Hence $dM=dt/\mu$. As the first event time has a density, $M(0)=0$, and so $M(T)=T/\mu$.

## Sources

- C. Aghamohammadi, C. Chandrasekaran and T. A. Engel, *A doubly stochastic renewal framework for partitioning spiking variability*, Nature Communications 16 (2025), 8656, Supplementary Information, Supplementary Note 1.1: Definition 1 (ordinary and equilibrium renewal processes) and the proof of Theorem 1, Eqs. (4)–(7) and (9), which give the exact mean using only the mean of $f$. <https://doi.org/10.1038/s41467-025-63821-4> (PMCID: PMC12484930)
