# Convolution model of pulsatile hormone secretion

In the convolution model of pulsatile secretion, a hormone's serum concentration is its secretion rate, a basal level plus Gaussian bursts, convolved with an elimination function. Deconvolution means estimating the burst times and heights and the elimination parameters from a sampled concentration series.

**Definition.** Let $C(t)$ be the serum concentration at time $t\ge0$, $S(t)$ the secretion rate and $E(s)$ the elimination function, so that

$$C(t)=\int_0^tS(z)\,E(t-z)\,dz+C(0)\,E(t).$$

The secretion rate is a basal rate $S_0>0$ plus a finite list of Gaussian events $k=1,\dots,K$ ($K\ge0$, finiteness taken here) at times $PP_k$ with heights $H_k>0$ and a common standard deviation $\mathrm{SecretionSD}>0$,

$$S(t)=S_0+\sum_{k=1}^{K}H_k\exp\Bigl(-\tfrac12\Bigl(\frac{t-PP_k}{\mathrm{SecretionSD}}\Bigr)^2\Bigr).$$

Elimination is either one-compartment with half-life $HL>0$, or two-compartment with half-lives $HL_1,HL_2>0$ and an amplitude fraction $f_2\in[0,1]$ of the second component (these domains taken here):

$$E(s)=e^{-\ln2\,s/HL}\qquad\text{or}\qquad E(s)=(1-f_2)\,e^{-\ln2\,s/HL_1}+f_2\,e^{-\ln2\,s/HL_2}.$$

The term $C(0)E(t)$ accounts for the hormone present at the first sample. With one-compartment elimination it is exact; with two-compartment elimination it assumes that all of that hormone came from one instantaneous secretion event at $t=0$.

## Context

Gaussian events are an approximation chosen for 10-minute sampling, at which brief secretory bursts appear as single elevated points. The parameters are estimated by weighted nonlinear least squares against data $Y_i$ with measurement errors $\mathrm{SEM}_i$. The linked page states the [fit measure and insertion index for AutoDecon](fit-measure-and-insertion-index-for-autodecon.md), not the full burst-selection algorithm.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source describes the events as Gaussian-shaped with heights $H_k$ and a common standard deviation, and it fits the heights through their base-ten logarithms, $\log H_k$, to keep them positive; its display of the secretion rate writes each event as $e^{\log H_k-\frac12((t-PP_k)/\mathrm{SecretionSD})^2}$. This page writes each event with the height $H_k$ itself and does not adopt that display. The source writes the events as a sum over $k$ without stating its range.

## Sources

- M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans, "AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing hormone secretory bursts: Description and validation using synthetic data", *Analytical Biochemistry* 381(1) (2008) 8–17, <https://doi.org/10.1016/j.ab.2008.07.001>; cited in the accepted author manuscript deposited in PubMed Central, <https://pmc.ncbi.nlm.nih.gov/articles/PMC2557553/>, whose numbering is used here: Methods, "A. Review of the deconvolution method", Eqs. 1–4, the description of the events and their heights, the positivity of $S_0$, the exactness remark on $C(0)E(t)$, and the Gaussian approximation.
