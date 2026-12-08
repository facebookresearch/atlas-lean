# Convolution model of pulsatile hormone secretion

In the convolution model of pulsatile secretion, a hormone's serum concentration is its secretion rate, a basal level plus Gaussian bursts, convolved with an elimination function. Deconvolution means estimating the burst times and heights and the elimination parameters from a sampled concentration series.

**Definition.** Let $C(t)$ be the serum concentration at time $t\ge0$, $S(t)$ the secretion rate and $E(s)$ the elimination function, so that

$$C(t)=\int_0^tS(z)\,E(t-z)\,dz+C(0)\,E(t).$$

The secretion rate is a basal rate $S_0>0$ plus a finite list of Gaussian events $k=1,\dots,K$ ($K\ge0$, finiteness taken here) at times $PP_k$ with heights $H_k>0$ and a common standard deviation $\mathrm{SecretionSD}>0$,

$$S(t)=S_0+\sum_{k=1}^{K}H_k\exp\Bigl(-\tfrac12\Bigl(\frac{t-PP_k}{\mathrm{SecretionSD}}\Bigr)^2\Bigr).$$

Elimination is either one-compartment with half-life $HL>0$, or two-compartment with half-lives $HL_1,HL_2>0$ and an amplitude fraction $f_2\in[0,1]$ of the second component (these domains taken here):

$$E(s)=e^{-\ln2\,s/HL}\qquad\text{or}\qquad E(s)=(1-f_2)\,e^{-\ln2\,s/HL_1}+f_2\,e^{-\ln2\,s/HL_2}.$$

## Context

Gaussian events are an approximation chosen for 10-minute sampling, at which brief secretory bursts appear as single elevated points. The parameters are estimated by weighted nonlinear least squares against data $Y_i$ with measurement errors $\mathrm{SEM}_i$. The linked page states the [fit measure and insertion index for AutoDecon](fit-measure-and-insertion-index-for-autodecon.md), not the full burst-selection algorithm.

## Remarks

The source's claims beyond the statement above. Johnson et al., accepted manuscript, Methods, "A. Review of the deconvolution method", Eq. 2: "$S(t)=S_0+\sum_k e^{\left[\log H_k-\frac12\left(\frac{t-PP_k}{\mathrm{SecretionSD}}\right)^2\right]}$"; after Eq. 2: "Note that the amplitudes of secretion events are expressed as the base ten logarithm of the height, log $H_k$, in order to constrain the heights to physiologically relevant positive values." After Eq. 4: "$C(0)$ in Eq. 1 is the concentration of the hormone immediately before the first datum point, i.e. at time equal to zero. This model is rigorously correct for Eq. 3, the single-compartment pharmacokinetic elimination model. However, for the two-compartment elimination model, Eq. 4, it is only correct under the assumption that all of the concentration at time $t = 0$ is the result of an instantaneous secretion event which occurs at this initial moment."

## Sources

- M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans, "AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing hormone secretory bursts: Description and validation using synthetic data", *Analytical Biochemistry* 381(1) (2008) 8–17, <https://doi.org/10.1016/j.ab.2008.07.001>; cited in the accepted author manuscript deposited in PubMed Central, <https://pmc.ncbi.nlm.nih.gov/articles/PMC2557553/>, whose numbering is used here: Methods, "A. Review of the deconvolution method", Eqs. 1–4, the description of the events and their heights, the positivity of $S_0$, the exactness remark on $C(0)E(t)$, and the Gaussian approximation.
