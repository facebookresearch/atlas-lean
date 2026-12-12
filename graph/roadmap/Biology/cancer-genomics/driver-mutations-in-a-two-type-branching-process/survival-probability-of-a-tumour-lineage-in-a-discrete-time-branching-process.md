# Survival probability of a tumour lineage in a discrete-time branching process

Model tumour growth as a discrete-time Galton–Watson process in which, at each time step, every cell independently either divides into two daughters with probability $(1+a)/2$ or dies with probability $(1-a)/2$, where the growth coefficient $a$ is the division probability minus the death probability per step. For every $0 < a < 1$, the lineage of a single cell goes extinct with probability $(1-a)/(1+a)$ and survives forever with probability

$$P_{\mathrm{surv}}(a) = 1 - \frac{1-a}{1+a} = \frac{2a}{1+a}.$$

Moreover $P_{\mathrm{surv}}(a)/a \to 2$ as $a \to 0^+$, so that $P_{\mathrm{surv}}(a) \approx 2a$ for $a \ll 1$.

## Remarks

**The source's claims beyond the statement above.** The source studies a two-type version of this process, in which "When a resident cell divides, one of the two daughter cells can receive an additional driver mutation (making it a mutant) with probability $u$ (Fig. 1)", and "We study two related models that differ in the growth dynamics of the resident cells." (Materials and methods, "The model"). Its first result reads (Results, first paragraph):

> Our first result applies to either version of the model. We find that, for reasonably small mutation rate $u$ (and reasonably large density limit $K$ in the logistic model), the additional driver mutation has no effect on the overall survival probability of the tumor. This is because the mutation generally occurs when the number of cells in the tumor is $\sim 1/u$ (or $K$, in the logistic model when $K < 1/u$) and there is no longer a chance for extinction.

## Sources

- J. G. Reiter, I. Bozic, B. Allen, K. Chatterjee, M. A. Nowak, "The effect of one additional driver mutation on tumor progression", *Evolutionary Applications* 6(1) (2013), 34–45, <https://doi.org/10.1111/eva.12020> (PMC3567469). Materials and methods, "The model"; Results, second paragraph (the survival probability) and first paragraph (the additional driver, see Remarks).
- I. Bozic, T. Antal, H. Ohtsuki, et al., "Accumulation of driver and passenger mutations during tumor progression", *Proc. Natl. Acad. Sci. USA* 107 (2010), 18545–18550, <https://doi.org/10.1073/pnas.1010978107>.
