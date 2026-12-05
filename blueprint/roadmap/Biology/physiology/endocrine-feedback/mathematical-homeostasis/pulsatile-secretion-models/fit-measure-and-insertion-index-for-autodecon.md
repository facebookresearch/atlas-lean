# Fit measure and insertion index for AutoDecon

AutoDecon finds the secretion bursts of a pulsatile hormone series automatically. It alternates fitting the convolution model, inserting a candidate burst where the fit would improve most, and removing bursts that are not statistically supported. This page defines only two of its components, the variance-of-fit and the probable position index, not the complete algorithm.

**Definition.** For finitely many data $Y_i$ at times $t_i$ ($i=1,\dots,n$) with uncertainties $\mathrm{SEM}_i>0$ (positivity taken here), and the [convolution model of pulsatile hormone secretion](convolution-model-of-pulsatile-hormone-secretion.md) with concentration $C(t)$, the *variance-of-fit* is

$$\mathrm{VoF}=\sum_i\Bigl(\frac{Y_i-C(t_i;H_z)}{\mathrm{SEM}_i}\Bigr)^2,$$

where $C(\cdot\,;H_z)$ is the model with given parameters and finitely many given events, plus one added secretion event of height $H_z$ at time $z$ with the model's common width. For a given trial height $H_z$, the *probable position index* is

$$\mathrm{PPI}(z;H_z)=\begin{cases}-\dfrac{\partial\,\mathrm{VoF}}{\partial H_z}&\text{if }\dfrac{\partial\,\mathrm{VoF}}{\partial H_z}<0,\\[1ex]0&\text{otherwise},\end{cases}$$

which the source describes as largest at the time where inserting a burst most decreases the variance-of-fit. The source's algorithm combines three modules, which this page describes but does not define:

1. *fitting*: weighted nonlinear least squares for the basal secretion, burst positions and heights, half-life and burst width, by the Nelder–Mead simplex method;
2. *insertion*: a presumed burst is inserted at a time where $\mathrm{PPI}$ is maximal;
3. *triage*: a statistical test decides whether a presumed burst is removed.

When fewer than about $20$ replicates are available, the uncertainty is taken as $\mathrm{SEM}_i=\sqrt{(\text{assay sensitivity}/2)^2+(Y_i\,\mathrm{CV}/100)^2}$, with $\mathrm{CV}$ the intra-assay coefficient of variation of the assay at its optimal range and the assay sensitivity, also called the minimal detectable concentration, twice the standard deviation of a large number of replicate measurements of a control sample of known zero hormone concentration; the source writes this term with "concentration$_i$", read here as the datum $Y_i$.

## Context

The source validates the algorithm on synthetic series and on luteinizing-hormone series; its error rates and its conclusions about sampling frequency are empirical. The Nelder–Mead method is not proved to converge in all cases, and the source uses fixed tolerances and an iteration cap.

## Depends on

- [Convolution model of pulsatile hormone secretion](convolution-model-of-pulsatile-hormone-secretion.md)

## Proof depends on

None.

## Expansion

This page specifies two quantities used by the algorithm; it states no theorem. This page defines $\mathrm{PPI}$ from the variance-of-fit itself, through the source's Eqs. 5–6, and does not adopt the source's displayed formula for the derivative (its Eq. 7). The triage test's weights and threshold are given in the source's section B.3 and are not restated here. The source writes $\mathrm{PPI}(z)$ and does not say at which height $H_z$ the derivative is evaluated: it calls $H_z$ the amplitude of a presumed event, and starts an inserted event's area from the difference between data and current model at its time. This page therefore keeps the trial height as an argument, $\mathrm{PPI}(z;H_z)$. It defines neither the set of candidate times $z$ nor the fitting module and the triage test, so no complete algorithm is defined here.

## Sources

- M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans, "AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing hormone secretory bursts: Description and validation using synthetic data", *Analytical Biochemistry* 381(1) (2008) 8–17, <https://doi.org/10.1016/j.ab.2008.07.001>; cited in the accepted author manuscript deposited in PubMed Central, <https://pmc.ncbi.nlm.nih.gov/articles/PMC2557553/>, whose numbering is used here: Methods, "B. The AutoDecon algorithm", B.1 (fitting module), B.2 (insertion module, Eqs. 5–7), Eq. 8, and B.3 (triage module).
